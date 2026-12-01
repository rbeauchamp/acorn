<!-- Before the first section, say in a few sentences what this change does and why, for a reader who has seen none of the discussion that led to it. Give each resolved challenge or issue its own closing keyword line (`Closes #<id>.`), and when an AI agent or model contributed, credit both the human contributor and the agent or model. -->

<!-- This description becomes the change's commit message when it is merged, so write it as a record of the change as it stands, not a history of its review. Say what the change claims, and never that the work is complete: the review protocol in docs/review-protocol.md decides that, for every author. A referee's report or short review counts only for the commit, title and description it read, so editing either after that review means the pull request is read again (and a post-pipeline edit that materially alters claims invalidates the validation pipeline's review). The review protocol's rule on a review finding that discloses a security vulnerability comes before everything this template asks for (docs/review-protocol.md, "The referee's review"). Keep the four sections below in every pull request, with their headings unchanged and in this order, and keep each up to date as the change evolves. Never leave a section empty: where it does not apply, write one line that says so and why. Write each paragraph and each list item on a single line. A section may hold `##` subsections, for example for what was measured or for the outside behaviour the change relies on. -->

# Mission accounting

<!-- What the change must keep true, and how that is known. Fill each line below; write "none" where a line does not apply, and say why. For a challenge pull request, name the challenge issue (`Closes #<id>.`), confirm that its frozen theorem or decision contract is unchanged and only the challenge's listed files are touched, credit the human contributor and any AI agent or model, and paste the result of running `./scripts/gate.sh` on the exact pull request head. -->

- Challenge and credit: <!-- for a challenge pull request, `Closes #<id>.`, the frozen theorem, algorithm requirement or contract established, for a challenge with registered targets that each registered target has its entry in the record of proved targets (`lean/AcornVerif/Landings.lean`), the touched files, and credit for the human contributor and any AI agent or model (`Agent: <name>` on its own line); write "none (not a challenge pull request)" otherwise -->
- Gate result: <!-- the `./scripts/gate.sh` result on the exact pull request head: paste its `gate:` lines, the last of which begins `gate: every merge check passed` when every check passes, here or in a fenced block below -->
- Computations on the agent: <!-- every computation made on the agent or on one of its learners in preparing this change, by any means (the binary, evaluation inside Lean, a re-implementation in any language): for each, what was computed, by what means and what it showed; for one that stepped the agent or a learner over one or more percepts, by any means, also the theorem of this change that checks its value, or that it was a run and under what authorization (CONTRIBUTING.md, "What counts as a run"); write "none" when none was made -->
- Mission properties: <!-- the properties of the project's purpose that this change depends on or affects, each stated so a reader could tell when it fails -->
- Formal claims: <!-- the proofs, types and checks in the code that express those properties, each named so a reader can find it; say so plainly when the change adds none -->
- Trusted base: <!-- the assumptions those claims rest on without proof, such as how a compiler, an operating system or an outside service behaves. A state the program's own callers must establish before it runs (a build that came first, a file that is current) is a precondition, not trusted base: check it where the program reads, or list it under Accepted risk with what the program does when it does not hold. -->
- Where proof would shrink it: <!-- which of those assumptions a proof could remove, and what that proof would need -->
- Specification consequences: <!-- for each specification the change adds or changes, what it requires, what it allows, what it rules out and what it leaves unsaid, in plain words with an example -->

# Decisions

<!-- One line for each choice the author made where another option was reasonable: the choice and its reason, so a later reader can see it and reverse it. -->

# Accepted risk

<!-- One line for each known way the change could fall short that it does not guard against, including review findings judged not to need a fix: the risk, and why accepting it is reasonable (its failure is cheap and easy to undo, or a guard would cost more than it saves). Write "None known." when there is none. -->

# Root cause (defect fixes only)

<!-- For a change that fixes a defect: the property that failed; the proof, type or check that should have made the failure impossible; the assumption the reasoning relied on in its place; the whole class of defects of that kind, how it was searched for, and each place found with what was done about it; and why the project let the defect arise unnoticed, followed link by link to something that can be changed, with that change. For any other change, write "Not a defect fix." -->
