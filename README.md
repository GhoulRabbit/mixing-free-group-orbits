# Mixing of all orders within the orbits of a free group action

Zirun Nie · Qiuzhen College, Tsinghua University · 13 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/mixing-free-group-orbits/) · [TeX source](paper.tex)

## Mixing actions with prescribed free group orbits

Can a free ergodic action of a free group be made mixing without changing its orbits?

Yes. Theorem 1.1 answers Robin Tucker-Drob’s question, recorded as Question 1.2 by Konrad Wróbel. The new action is free and mixing of all orders. It agrees with the original action on any prescribed finite set of words outside a set of arbitrarily small measure. The rank may be finite or countably infinite.

Every free ergodic orbit equivalence class is dense in the space of mixing actions for Tikhonov’s topology. For a target mixing through order r, Theorem 1.3 gives uniform convergence over all tuples of group elements for each fixed list of at most r events. For the original action as target the orbits can be kept identical and each fixed transformation can converge in the uniform metric.

For rank at least two the first construction is Borel in the input action. It gives a Borel reduction of orbit equivalence on free ergodic actions to orbit equivalence on actions mixing of all orders.

## 保持轨道的自由群混合作用

自由群的自由遍历保概率作用能在保持轨道不变的条件下改成混合作用吗？

可以。定理 1.1 回答 Wróbel 论文中 Tucker-Drob 的第 1.2 问，并把结论加强到任意有限阶混合。预先指定有限多个群元素，还能让它们在任意接近全测度的集合上保持原来的作用。定理 1.3 允许另选一个混合作用作为目标，在指定的轨道等价类里对所有群元素同时逼近相关函数。另证秩至少为二时可作 Borel 选择。

## Relation to earlier work

Miller and Tserunyan obtained ergodic generators. Wróbel obtained weak mixing on every infinite subgroup. Bowen proved weak density of orbit equivalence classes. The present argument fixes an ergodic subforest chosen to make long prescribed paths unlikely to remain pinned, simulates Markov kernels by slides and compares successive sampling scales. A separate averaging argument at the first scale avoids imposing higher mixing on a two-point target.

[Wróbel, Question 1.2 (Tucker-Drob)](https://arxiv.org/pdf/2608.20165v2#page=2) · [Miller–Tserunyan, Theorem 1.3](https://arxiv.org/pdf/1704.06019v2#page=4) · [Bowen, Theorem 1.1](https://doi.org/10.4171/GGD/329) · [Tikhonov, Lemma 1](https://arxiv.org/pdf/1207.5255#page=2)

## Verification and scope

[Lean proof and guide](lean/) · [Axiom audit](lean/verification.txt)

Lean 4.19.0 verifies the kernel identities, uniform loss of dependence, splitting and isolated replacements on tested trees, the new-letter estimate and the trial-position average for bounded observations. The audit covers 87 named results in 12 modules. The forest, simulation, assembly across scales, Borel choice, orbit arguments and rank-one case are in the paper. The two main theorems have not been fully formalized. Separate rational checks cover 1,440 kernel cases, 360 Gram estimates, 12,393 terms of tree expansions, 261 root choices, 1,296 pairs of color-preserving compositions and the failure of an unspaced simulation.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, an AI assistant from OpenAI, identified the question, developed the arguments, drafted the paper, implemented the partial formalization and ran the formal and finite checks. This is a research preprint.

PDF SHA-256 `1b21d32344e3e2bd9e4754e3d2a68f697fb66b3fe4556f919e4f1298a1e1b6df`.

## Citation

Zirun Nie. Mixing of all orders within the orbits of a free group action. Preprint, version 1.0, 13 December 2026. https://ghoulrabbit.github.io/mixing-free-group-orbits/
