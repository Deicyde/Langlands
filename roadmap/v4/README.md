# Liu v4 roadmap proposal

This opt-in roadmap follows [Jihao Liu's fourth version](https://jihaoliu.org/abs/2612.0205v4/) of 1 January 2027. It indexes **212 numbered entries in 25 sections**, classifies **827 relationships** between them and describes **15 conditional interfaces**. Use it to find the inputs to a proof, check where a hypothesis enters or choose a result to formalize.

The map includes definitions, setup, examples and local claims alongside 11 theorems and 63 propositions. Only Theorem 1.2 currently has a direct Lean target in this map. Its correspondence with the paper still merits mathematical review.

## Start with the reduction to occurrence

Read the following steps backwards from the proof on pp. 526–527.

1. **Theorem 1.2.** Proposition 2.4 supplies a single source parameter. Proposition 2.5 transports the comparison on the common good locus. Apply Theorem 1.3 after passing to the faithful action on the target's full based root datum. The Dynkin diagram alone loses the action on the central torus. Keep the semisimple part of Frobenius and check the simultaneous level condition.
2. **Theorem 1.3.** Proposition 3.8 reduces the problem to uniform occurrence, supplied by Theorem 25.7. Check that the input survives finite separable extensions, passage to Levi factors and central twists.
3. **Theorem 25.7.** The eight rows on p. 526 use six distinct results. Split and quadratic types D share 6.4. Triality and the exceptional types share 25.6. The change to a pinned representative also uses 2.1.
4. **Theorem 25.6.** Follow the split and varying constructions separately into 24.4. The auxiliary-place argument in 25.4 applies only when the open is the whole curve. A traversal includes the union of branches, even when a particular application needs only one.

## What changes from v1

The original map covers 483 numbered items in the 2,596-page manuscript. The 532-page v4 has its own numbering, proof boundaries and case analysis. Counts across versions cannot measure how much Lean work has been completed.

- The v4 dashboard follows the case split in 25.7. [cases.json](cases.json) retains the type and characteristic keys used by existing tools. The eight rows in `dispatch` describe the mathematical cases.
- The section files retain the repository's `cites` field for reading order. [dependencies.json](dependencies.json) separately records which conclusions a proof uses, with page references and reasons.
- The default dashboard and issue synchronizer continue to use the original map. Concepts, goal metadata and tasks are shared. [crosswalk.json](crosswalk.json) suggests related v4 locations for existing work. An empty list means no correspondence has been asserted. Legacy task descriptions and milestones can still refer to v1.

## Reproduce the preview

Run these commands from the repository root with Python 3 in UTF-8 mode. The checked-in data suffice to build the preview.

    python3 scripts/roadmap.py --v4 check
    python3 scripts/roadmap.py --v4 stats
    python3 scripts/roadmap.py --v4 show 1.2 2.4 2.5 3.8 25.7 Hu26c
    python3 scripts/roadmap.py --v4 path 1.2
    python3 scripts/roadmap.py --v4 inputs 1.2
    python3 scripts/roadmap.py --v4 inputs 1.2 --boxed
    python3 scripts/roadmap.py --v4 tasks
    python3 scripts/test_scripts.py TheRoadmap
    python3 scripts/dashboard/build.py _site-v4 --offline --v4

Open `_site-v4/index.html`. Omit `--offline` to use the usual read-only GitHub collectors. The builder reads available Lean check files and writes a local page. It does not publish the page or synchronize issues.

Try the three traversals of 1.2 above.

| Command after `--v4` | Question it answers |
|---|---|
| `path 1.2` | What should I read first? This reaches 209 entries including the root, definitions and local material. |
| `inputs 1.2` | Which results enter the argument, including conditional branches? |
| `inputs 1.2 --boxed` | What remains to prove if I assume the three full interfaces at 1.3, 2.4 and 2.5? |

Reading order is a planning aid. Approximate word counts count overlapping proof spans once. A share of indexed text measures neither proof difficulty nor Lean completion.

## How we extracted and classified dependencies

1. **Locate numbered items.** The local extraction pass read the PDF table of contents and named destinations. It recorded each item's label, section and page, then located internal links and bibliography references by page and vertical position. The resulting section records are in [theorems/](theorems/).
2. **Locate the argument.** Match each statement to its proof spans, including deferred proofs and claims nested inside other proofs. Keep links inside the proof separate from nearby references. [evidence.json](evidence.json) retains the spans, candidate references, selected inputs and interface summaries. [citations.json](citations.json) separates bibliographic references by location.
3. **Check the mathematical use.** Read the statement and the step where a result enters. Identify the conclusion consumed, the hypotheses already supplied and the branch in which it applies. Check displayed equations and intermediate calculations for uses without hyperlinks. A link can instead point to an example, a comparison or a later proof using the same method.
4. **Record and reconcile.** In `dependencies.json`, `A → B` means that the entry for A refers to B. Each edge has a `role`, `pages` and `why`. Resolve competing readings against the cited step, then check the proof and reading graphs separately for cycles. The extraction and review tools were run locally. This proposal includes their reviewed data and the repository checks, without the manuscript or the local extraction scripts.

| Role | What A takes from B | Follow in `inputs` |
|---|---|---|
| `logic` | A proved conclusion | Yes |
| `branch` | A conclusion under a case-specific hypothesis | Yes |
| `local` | A claim internal to a proof | Yes |
| `mixed` | A conclusion together with notation, a construction or a method | Yes |
| `definition` | Definitions, notation or setup | No |
| `given` | A condition supplied to A or checked by A | No |
| `joint` | A shared proof | No |
| `method` | A proof technique alone | No |
| `context` | A comparison or indirect reference | No |

**Three examples illustrate the distinction.**

- **A supplied hypothesis.** Proposition 2.5 assumes the comparison it transports. The proof of 1.2 obtains that comparison from 2.4. Thus `2.5 → 2.4` is `given`, while `1.2 → 2.4` is `logic`.
- **A borrowed method.** The proof of 22.5 borrows an argument from 23.3 without assuming its conclusion. Treating every forward reference as a proof input would create a false obligation.
- **An earlier part of a result.** On p. 197, 13.2 uses preservation of nilpotent support under perverse cohomology from 13.1(d)(vi). The later assertion 13.1(g)(iv) itself needs 13.2. The reverse link is marked `staged`. Both traversals omit the whole-node link to avoid a cycle. The earlier fact remains an obligation and should be stated separately in Lean.

## Using black boxes

[pieces.json](pieces.json) summarizes the interfaces. Of the 15, 13 allow a traversal to stop under the full original hypotheses. The two partial interfaces, 2.1 and 22.10, leave further obligations visible. The requested root always expands. The `uses` list in `evidence.json` records direct mathematical consumers, including uses of earlier parts of a result.

For example, isolate the lattice and pairing facts and the fixed-coset calculation of 2.1(8)(d) before proving 2.9. The independence and pullback assertions in (8)(c) still require 2.9. Assuming all of 2.1 here would conceal that dependency.

A black box is a conditional proof boundary. In Lean, make the required hypothesis explicit and track how to discharge it. The roadmap adds no Lean axioms. The bibliography in [sources.json](sources.json) uses numeric identifiers in bibliography order and preserves printed labels in `key`. External citations remain unchecked against their originals. No v1 verification status carries over.

## Five rounds of independent AI review

Three separate GPT-6.3 Astra sessions at extra-high reasoning effort reviewed each round. Each reviewer covered all 25 sections, all 212 entries, the full set of candidate relationships and all 15 interfaces independently, without seeing the other reports. In rounds 2–5 each reviewer also checked the eight case rows against the same frozen revision for that round.

| Round | Relationships presented to each reviewer | A | B | C |
|---|---:|---:|---:|---:|
| 1 | 786 | 52 | 87 | 28 |
| 2 | 815 | 0 | 22 | 28 |
| 3 | 822 | 4 | 10 | 0 |
| 4 | 827 | 1 | 0 | 2 |
| 5 | 827 | 0 | 0 | 0 |

A, B and C count findings in individual reports. They can overlap and include classification and wording issues. They do not count errors in Liu's paper. Reviewers could propose missing links. The first round yielded 815 distinct relationships after reconciliation.

After each round with substantive findings, we revised the affected entries and started the count again on a new snapshot. For example, round 4 corrected the scope of the group action in 1.3. The review stopped when all three reports on the same fifth snapshot found no substantive issue.

The review covered the internal dependency map, including the direction and scope of each use. It did not reprove the paper line by line, verify external references or certify the Lean statements. The individual review logs and frozen snapshots remain local. The table records the review history of this revision only.

## Updating the roadmap when v5 appears

**Detect the release.** Follow [Liu's version history](https://jihaoliu.org/abs/2612.0205/) from the dashboard. The static page stays pinned to v4. A separate local preview service can warn about a new version or a changed v4 file. That service is outside this proposal. Refreshing GitHub activity does not update the mathematics.

**Prepare a separate candidate.** Record the new version, date, source URL and file checksum. Keep the reviewed v4 data available. If a file changes under the same version number, compare it with the previous copy before reusing page references. Keep both manuscripts outside the repository.

**Match statements before copying links.** Compare hypotheses, conclusions and proof locations, including results that have been split, merged, removed or renumbered. Record old and new identifiers and flag unresolved matches. A statement can remain unchanged while its proof uses different inputs.

**Rebuild and review.** Re-extract the proof spans and references for the new manuscript. Recheck changed arguments, the results that use them, case distinctions, black boxes, external citations and Lean target mappings. Recompute reading order and text shares. Repeat the independent review on a frozen candidate and report its findings separately.

**Enable the new version explicitly.** Add a version selector and tests for the candidate in the roadmap reader and dashboard builder. The current `--v4` commands validate v4 only. Compare both previews before changing defaults. Preserve issue identities and review task descriptions, source references and goal mappings before switching the issue synchronizer. Publication and migration remain separate maintainer decisions.

## Contributing a correction

1. Give the version, item number, page and proof step. Explain the mathematical use in your own words. Keep the paper and verbatim excerpts out of the repository.
2. For a dependency change, give the source and target numbers, proposed role and reason. Update `dependencies.json` and the corresponding evidence, reading links and affected interface consumers. For a new Lean link, check the exact declaration and hypotheses before recording it.
3. Run `python3 scripts/roadmap.py --v4 check` and `python3 scripts/test_scripts.py TheRoadmap`. Inspect the affected entry with `show` and compare `inputs` with `path`. For a dashboard change, rebuild the offline preview and inspect the relevant entry.
