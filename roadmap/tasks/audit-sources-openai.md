---
title: Check what the paper uses from three preprints on geometric Langlands
kind: audit
area: geometric-langlands
milestone: M1
level: large
theorems: 4.8, 4.12, 4.14, 6.2, 9.1
sources: 157, 158, 159
status: done
---
The paper cites three preprints of 2026 from the repository openai/math at one fixed commit (sources 157, 158 and 159). Source 158 gives a restricted geometric Langlands equivalence in positive characteristic. Source 159 is used for theta data and for the geometry of spectral components. Source 157 is only mentioned in the text, so confirm that no theorem depends on it.

Read them next to the theorems that use them. Confirm or correct the entries in [sources.json](../sources.json), mark each with `"checked": "your login, date"`, note the hypotheses on the characteristic, and find out whether any of these results has been formalized.

**Done when** the entries are confirmed or corrected, with a summary in `roadmap/notes/source-157-159.md`.
