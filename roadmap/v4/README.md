# Version 4 roadmap proposal

This opt-in map follows [Liu, version 4](https://jihaoliu.org/abs/2612.0205v4/), dated 1 January 2027. The default map and the issue synchronizer still use version 1. No paper files are needed.

## Reproduce the preview

Run from the root with Python 3 in UTF-8 mode.

    python3 scripts/roadmap.py --v4 check
    python3 scripts/roadmap.py --v4 stats
    python3 scripts/roadmap.py --v4 show 1.2 2.4 2.5 3.8 25.7 Hu26c
    python3 scripts/roadmap.py --v4 path 1.2
    python3 scripts/roadmap.py --v4 inputs 1.2
    python3 scripts/roadmap.py --v4 inputs 1.2 --boxed
    python3 scripts/roadmap.py --v4 tasks
    python3 scripts/test_scripts.py TheRoadmap
    python3 scripts/dashboard/build.py _site-v4 --offline --v4

Open _site-v4/index.html. Omitting --offline uses the usual read-only GitHub collectors. Existing Lean check files are discovered automatically. The builder never publishes the page. A maintainer can select --v4 in the dashboard workflow after review. Historical counts for version 1 are deliberately omitted in this view.

## What to review first

1. Theorem 1.2 takes one source parameter from 2.4, transports it by 2.5 and applies 1.3. Preserve the semisimple part, the common good locus and the simultaneous level condition. Proposition 2.5 assumes the comparison as input. Calling 2.4 inside its proof would couple two separate steps.
2. Theorem 1.3 combines 3.8 and 25.7. Check the finite separable extensions, Levi factors and central twists. The eight rows on page 526 select six occurrence inputs of 25.7. The change to a pinned representative also uses 2.1. The global deduction is shared across the table.
3. For 25.6, separate the split and varying constructions feeding 24.4. The auxiliary place argument in 25.4 is conditional on the open being the full curve. The graph takes the union of branches.
4. Review the external interfaces in pieces.json. In particular 2.1(8) needs the correct projection and Hecke compatibility. The reference on page 10 to 2.9 discharges independence of choices. The table describes assumptions to discharge, never new Lean axioms.

## Data contract and limits

- The 25 section files use the repository schema. The additional label distinguishes the 11 Theorems, 63 Propositions and other numbered items. 1.1 is background. Words are approximate PDF token counts. Shared and nested spans are counted once. Shares measure a fraction of indexed text only. Milestones group work by topic.
- The cites field is an acyclic reading graph. A path from 1.2 reaches 209 entries. This is neither a minimal proof nor an estimate of progress. The sidecar evidence.json records selected inputs, local claims, provisional reading links, proof spans (page and vertical coordinate), roles, branch conditions and interface contracts. A selected input may itself be a local claim. Method references, hypotheses and setup references require interpretation. For example 22.5 borrows a method from 23.3 without assuming its conclusion. The joint proof of 10.13 and 10.14 treats the trivial centre as a special case.
- In dependencies.json each entry points to its inputs. The inputs command follows logic (a result), branch (conditional use), local (a claim inside a proof) and mixed (a result plus another use). It skips definition (setup), given (a supplied or checked condition), joint (shared proof), method (borrowed argument) and context (indirect reference). A staged link requires only an earlier part of a statement. For example 2.9 uses the coset calculation of 2.1(8)(d) before establishing the compatibility of (8)(c). Both whole-node traversals omit staged links to avoid circularity. The interface still lists direct mathematical uses of the earlier parts.
- With --boxed a traversal stops at a dependency with a full conditional interface. The requested root still expands. A partial interface does not stop traversal. Each contract summarizes the result under the full original hypotheses. The uses list covers direct proof consumers only. A shorter traversal changes which assumptions remain open. It does not certify their proofs.
- Titles are editorial descriptions. Section goals, concept tags and distances are planning aids. Entries with only a section goal need a more precise mathematical summary. Even selected inputs require reviewer confirmation.
- Numeric source IDs follow bibliography order. The key field gives the printed label. citations.json keeps proof and nearby references separate. A citation in a statement without a proof can be an external input. The source results are unchecked citation locations in Liu, pending verification against the originals. No version 1 verification marks transfer.
- The concepts, goal metadata and task files are shared with the original map. crosswalk.json gives related v4 locations only. Empty lists mean no mapping has been asserted. Legacy task prose and milestone labels refer to v1. New tasks default to no associated v4 result. Only the main theorem has a direct Lean target here. Its correspondence still merits mathematical review.
- Preserve the existing issue identities. A switch of the issue synchronizer would require separately reviewing each legacy task body, source reference and goal mapping. This proposal leaves that decision with maintainers.
