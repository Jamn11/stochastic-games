# Cubical Brouwer dependency

These three modules are a port of the cubical Brouwer part of [harfe's fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) at commit [11a9f041246d28374edae384241757f9a0cbd5e4](https://github.com/harfe/fixed-point-theorems-lean4/tree/11a9f041246d28374edae384241757f9a0cbd5e4). The upstream MIT license is in [LICENSE](LICENSE). Only the proof of the cube theorem and its combinatorial prerequisites are used.

Port changes for Lean 4.19.0 comprise narrower imports, the older Fin.ofNat' names, explicit coercions, and local proof replacements for changed lemmas and simp behavior. In particular the unit cube is the subtype of functions from Fin n to the reals with every coordinate in [0,1]. The final theorem takes an arbitrary continuous map of that cube to itself.
