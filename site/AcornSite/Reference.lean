import VersoManual

open Lean Elab
open Verso ArgParse Doc Elab Genre.Manual

namespace AcornSite

block_extension Block.fenced (language shown : String) where
  data := Json.arr #[.str language, .str shown]
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    some <| fun _ _ _ data _ => do
      let .arr #[.str language, .str shown] := data
        | Verso.reportError s!"Expected a language and a text, got {data}"; pure .empty
      return html%{<pre><code class={"language-" ++ language}>{shown}</code></pre>}

@[role]
def decl : RoleExpanderOf Unit
  | (), inlines => do
    let code ← Lean.Doc.onlyCode inlines
    let text := code.getVersoCode
    let written := text.toName
    let resolved ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom code written)
    unless resolved == written do
      throwErrorAt code "write the full name {resolved}"
    ``(Verso.Doc.Inline.code $(quote text))

@[role]
def leanModule : RoleExpanderOf Unit
  | (), inlines => do
    let code ← Lean.Doc.onlyCode inlines
    let text := code.getVersoCode
    let written := text.toName
    unless written.toString == text && ((← getEnv).getModuleIdx? written).isSome do
      throwErrorAt code "{text} is not a module this document imports"
    ``(Verso.Doc.Inline.code $(quote text))

@[role]
def splice : RoleExpanderOf Unit
  | (), inlines => do
    let term : Term := ⟨← SyntaxUtils.parseStrLitAsCategory `term (← Lean.Doc.onlyCode inlines)⟩
    ``(Verso.Doc.Inline.text ($term : String))

@[role]
def spliceCode : RoleExpanderOf Unit
  | (), inlines => do
    let term : Term := ⟨← SyntaxUtils.parseStrLitAsCategory `term (← Lean.Doc.onlyCode inlines)⟩
    ``(Verso.Doc.Inline.code ($term : String))

@[code_block]
def sh : CodeBlockExpanderOf Unit
  | (), text => ``(Verso.Doc.Block.other (Block.fenced "sh" $(quote text.getVersoCodeBlock)) #[])

structure SplicedArgs where
  language : Ident

instance : FromArgs SplicedArgs DocElabM where
  fromArgs := SplicedArgs.mk <$> .positional `language .ident

@[code_block]
def spliced : CodeBlockExpanderOf SplicedArgs
  | { language }, text => do
    let term : Term := ⟨← SyntaxUtils.parseStrLitAsCategory `term text⟩
    ``(Verso.Doc.Block.other (Block.fenced $(quote language.getId.toString) ($term : String)) #[])

structure StatementArgs where
  name : Ident

instance : FromArgs StatementArgs DocElabM where
  fromArgs := StatementArgs.mk <$> .positional `name .ident

@[block_command]
def statement : BlockCommandOf StatementArgs
  | { name } => do
    let resolved ← realizeGlobalConstNoOverloadWithInfo name
    unless resolved == name.getId do
      throwErrorAt name "write the full name {resolved}"
    unless (← getConstInfo resolved) matches .thmInfo _ do
      throwErrorAt name "{resolved} is not a theorem"
    let signature ← PrettyPrinter.ppSignature resolved
    let text := "theorem " ++ signature.fmt.pretty 100 ++ "\n"
    ``(Verso.Doc.Block.other (Block.fenced "lean" $(quote text)) #[])

private def resolveCanonicalExtension (kind : String) (name : Ident) (allowed : Array Name) :
    DocElabM Name := do
  let resolved ← realizeGlobalConstNoOverloadWithInfo name
  unless allowed.contains resolved do
    let expected := String.intercalate ", " (allowed.toList.map toString)
    throwErrorAt name
      "{kind} `{name.getId}` resolved to `{resolved}`, expected one of: {expected}"
  return resolved

@[part_command Lean.Doc.Parser.Block.command]
def admitPartCommand : PartCommand
  | .command v => do
    if v.name.getId == `include then
      match ← PartElabM.liftDocElabM (parseArgs v.args) with
      | #[.anon (.num _), .anon (.name target)]
      | #[.anon (.name target)] =>
        unless (`AcornDocs).isPrefixOf target.getId do
          throwErrorAt target "unadmitted include target `{target.getId}`"
        throwUnsupportedSyntax
      | _ => throwErrorAt v.stx "invalid arguments to `include`"
    else if v.name.getId == `includeLiterate then
      throwErrorAt v.name "unadmitted part command `includeLiterate`"
    else
      throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.command]
def admitBlockCommand : BlockExpander
  | .command v => do
    withRef v.stx <| withFreshMacroScope <| withIncRecDepth <| do
      let resolved ← resolveCanonicalExtension "block command" v.name #[``AcornSite.statement]
      let argVals ← parseArgs v.args
      let genre := (← readThe DocElabContext).genreSyntax
      if resolved == ``AcornSite.statement then
        let parsed : StatementArgs ← ArgParse.parse argVals
        let termStx ← statement parsed
        ``(Verso.Doc.Block.concat (genre := $(⟨genre⟩)) #[$termStx])
      else
        throwErrorAt v.name "unadmitted block command `{resolved}`"
  | _ => throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.role]
def admitRole : InlineExpander
  | .role v => do
    withRef v.stx <| withFreshMacroScope <| withIncRecDepth <| do
      let resolved ← resolveCanonicalExtension "role" v.name
        #[``AcornSite.decl, ``AcornSite.leanModule, ``AcornSite.splice, ``AcornSite.spliceCode]
      let argVals ← parseArgs v.args
      let genre := (← readThe DocElabContext).genreSyntax
      let parsed : Unit ← ArgParse.parse argVals
      let termStx ←
        if resolved == ``AcornSite.decl then decl parsed v.content
        else if resolved == ``AcornSite.leanModule then leanModule parsed v.content
        else if resolved == ``AcornSite.splice then splice parsed v.content
        else if resolved == ``AcornSite.spliceCode then spliceCode parsed v.content
        else throwErrorAt v.name "unadmitted role `{resolved}`"
      ``(($termStx : Verso.Doc.Inline $(⟨genre⟩)))
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.codeblock]
def admitCodeBlock : BlockExpander
  | .codeblock v => do
    let some nameStx := v.name?
      | return ← ``(Verso.Doc.Block.code $(quote v.getVersoCodeBlock))
    withRef v.stx <| withFreshMacroScope <| withIncRecDepth <| do
      let resolved ← resolveCanonicalExtension "code block" nameStx
        #[``AcornSite.sh, ``AcornSite.spliced]
      let argVals ← parseArgs v.args
      let genre := (← readThe DocElabContext).genreSyntax
      let termStx ←
        if resolved == ``AcornSite.sh then
          let parsed : Unit ← ArgParse.parse argVals
          sh parsed v.content
        else if resolved == ``AcornSite.spliced then
          let parsed : SplicedArgs ← ArgParse.parse argVals
          spliced parsed v.content
        else
          throwErrorAt nameStx "unadmitted code block `{resolved}`"
      ``(Verso.Doc.Block.concat (genre := $(⟨genre⟩)) #[$termStx])
  | _ => throwUnsupportedSyntax

@[block_expander Lean.Doc.Parser.Block.directive]
def admitDirective : BlockExpander
  | .directive v =>
    throwErrorAt v.name "unadmitted directive `{v.name.getId}`"
  | _ => throwUnsupportedSyntax

end AcornSite
