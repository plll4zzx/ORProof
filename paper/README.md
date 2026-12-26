# ORProof technical report

> Writing date: 2026-12-25
>
> Scope: English LaTeX draft, reproducible examples, and outstanding work for the discrete optimization study.

## 1. Read and build

Open the [compiled report](main.pdf) or start with [main.tex](main.tex). The source uses standard LaTeX packages, TikZ figures, and an inline [bibliography](sections/references.tex). It does not require BibTeX, shell escape, Python, or Lean to typeset the paper.

From the repository root, run the following command with Tectonic. Its first run may download TeX packages and fonts.

```sh
cd paper
tectonic main.tex
```

## 2. Edit the draft

The [introduction](sections/introduction.tex) presents the motivating examples. The [research model](sections/semantics.tex), [proofs](sections/proofs.tex), and [revision protocol](sections/revisions.tex) describe the approach. The [evaluation](sections/evaluation.tex) separates fresh measurements from historical observations. The [discussion](sections/discussion.tex) covers related work, limitations, and conclusions.

The [research status index](sections/agenda.tex) links to the [T4 theorem](sections/t4.tex), [E2 measurements](sections/e2.tex), three open theorem targets and three planned studies. T4 proves a conditional result for the protocol model. Establishing that the host implements all its assumptions remains open. Search for `\pending{` in the section sources to find each note. Resolve the corresponding index entry when a claim changes. The author list, affiliations, contact information, and public artifact location are still open.

## 3. Reproduce the results

Use the [artifact appendix](sections/artifacts.tex) to create an isolated export of commit `24a2767d3f3829147b032f88f46453711c685031`. Run the [paired sweep](sections/sweep.tex) from that export. The reference version's freeze checker counts files in `paper/` as additional source material, including ignored build files. Keep the paper outside the exported tree. The export does not include later development changes.

The paper includes separate provenance for historical revision costs. Replaying a functional test does not reproduce the original wall-clock observation.

### 3.1 T4 proof and E2 results

[Appendix C](sections/edits.tex) gives the labeling arguments and replay commands. The [Lean proof](supplement/T4.lean) requires only Lean 4.19.0. The [axiom report](supplement/results/T4.txt) covers twelve declarations. The [mutation driver](supplement/e2.py) uses the original interpreter, instance checker, and Lean packages from the exported snapshot.

The saved measurements include [grid and panel results](supplement/results/finite.jsonl), [prefix audits](supplement/results/prefix.jsonl), [full audits](supplement/results/lean.jsonl), and [scope, premise, and comparison controls](supplement/results/controls.jsonl). Raw failures are preserved. An open proof or a timeout does not establish a program error.

To regenerate the table from the saved measurements, run the following from the repository root with Python 3.11. The renderer reports the aggregate counts on standard error.

\`\`\`sh
python -B paper/supplement/tabulate.py | cmp - paper/sections/e2rows.tex
\`\`\`
