---
title: Confirm where the paper's other sources prove what it uses
kind: audit
area: foundations
milestone: M1
level: starter
shared: yes
theorems: 3.4, 5.3, 6.6
---
[sources.json](roadmap/sources.json) lists, for each of the 196 references, the results that the paper uses and the theorems that use them. The entries were written from the citations in the paper, without opening the sources. Those with `"sure": false` are the least certain. `python3 scripts/roadmap.py unchecked` lists what is left, the most used sources first.

Pick a source that you know and open it. Is the cited result there, does it say what the entry says, and are its hypotheses satisfied where the paper uses it? Correct the entry, and add `"checked": "your login, date"`. One pull request may cover any number of sources. This task stays open until the list is empty.

**Done when** every entry is checked.
