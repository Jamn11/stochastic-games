# Verification and reproduction

This directory contains the Lean sources for two existence proofs and separate audit files. Every claim about a formal theorem refers to its actual type and the definitions in the sources. None of the verification utilities is an input to the mathematical proofs.

## Core checks

Run the commands from this directory, with [elan](https://github.com/leanprover/elan) and Git installed. The project pins [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and [mathlib at v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The transitive package revisions are recorded in [lake-manifest.json](lake-manifest.json).

```sh
sh verify.sh --cache
python3 proof_paths.py
python3 browse.py --verify
```

The cache flag downloads the precompiled dependencies. It can be omitted when the cache is in place. The optional Python commands check the source import graph, proof references and offline browser. They use Python 3.10 or later without extra packages. To limit concurrency on a small machine use `export LEAN_NUM_THREADS=2`. The commands in [verify.sh](verify.sh) can also be run individually.

| File | Purpose |
|---|---|
| [Build.txt](Build.txt) | Build from a fresh project directory with only package dependencies cached |
| [Theorems.txt](Theorems.txt) | Short statement and axiom audit of the two proofs |
| [SpecificationAudit.txt](SpecificationAudit.txt) | The public-history trajectory model and its link to both theorems |
| [HistoryAudit.txt](HistoryAudit.txt) | A separate check using arrays indexed by the number of observations |
| [ConditionalAudit.txt](ConditionalAudit.txt) | Uniqueness of the probability law from its one-step conditionals |
| [GeneralAudit.txt](GeneralAudit.txt) | Intermediate statements and axiom dependencies of the multistate proof |
| [Audit.txt](Audit.txt) | The one-live-state proof and its expanded conclusion |
| [PaperAudit.txt](PaperAudit.txt) | The finite-data alternative in the general paper |
| [ExampleAudit.txt](ExampleAudit.txt) | The cyclic example and the obstruction to stationarity |
| [ProofPaths.txt](ProofPaths.txt) | Source file dependencies shared by the two proofs |
| [ProofTerms.txt](ProofTerms.txt) | Paths through actual references in theorem bodies |
| [ProofBrowser.html](ProofBrowser.html) | Self-contained offline browser with Lean source lines, type references and value references |
| [Compare.txt](Compare.txt) | Compiled comparison of each single file with the modular library |
| [SingleNanoda.txt](SingleNanoda.txt) | Separate Rust checks for the single-file proofs |
| [Replay.txt](Replay.txt) | Replay of the project modules in Lean |
| [Fresh.txt](Fresh.txt) | Replay of the selected theorems with all required dependencies from an empty environment |
| [Lean4Lean.txt](Lean4Lean.txt) | Additional per-module verification |
| [Nanoda.txt](Nanoda.txt) | External check of exported terms and separately printed statements |
| [ModelNanoda.txt](ModelNanoda.txt) | Second external check for the time-indexed and conditional formulations |
| [Export.txt](Export.txt) | Names, type and value references, axioms and digest of the export |
| [NegativeControl.txt](NegativeControl.txt) | Expected rejection of an intentionally ill-typed copy |

The audited mathematical statements have only `propext` (propositional extensionality), `Classical.choice` and `Quot.sound` (quotient soundness) as axioms. There are no additional game-theoretic or topological axioms, proof holes, or native computation axioms. The fixed point theorem for a cube is proved in the [included third-party sources](FixedPointTheorems/README.md).

## What the replays do

[Replay.lean](Replay.lean) imports the compiled modules to obtain the declarations. In a second environment it imports just the external dependencies. It rejects a project axiom, then rechecks the mathematical declarations with `Lean.Environment.replay` in import order. It ignores unsafe or partial compiler code, as Lean's replay routine does. The dependency walk separately rejects such a declaration if reached from any of the selected theorems. A repeated generated lemma may be reused only after comparing its type, universe parameters and value.

[Fresh.lean](Fresh.lean) starts its verification environment with `mkEmptyEnvironment 0`. Its input is the dependency closure of the 21 names in [targets.txt](targets.txt), including the required Lean and mathlib declarations. It rejects any unexpected axiom or unsafe or partial dependency. It replays those declarations through Lean's kernel, checks every resulting type against the source and checks the proof terms of the selected theorems. The replays use Lean's own kernel. Neither utility supplies proofs to the library.

[HistoryAudit.lean](HistoryAudit.lean) and [ConditionalAudit.lean](ConditionalAudit.lean) are separate clients of the library. The former specifies the observations as arrays indexed by time. The latter derives the unique finite trajectory law from consistent prefix distributions whose positive-probability conditionals describe the given game. For each fixed payoff target, both formulations are equivalent to the stated finite sum. The proofs are checked by Lean with the other audit files. The 21 names in the main export and both replays are the library theorems listed in `targets.txt`. The separate audit-file statements are outside that list. They have a second external check described below.

## Reading actual proof references

[ProofTerms.lean](ProofTerms.lean) reads the safe, nonpartial declarations of the project from Lean. It extracts references in expressions for values and types separately and records the source ranges supplied by Lean. [browse.py](browse.py) traces theorem constants occurring in proof bodies, including generated helpers. It checks that the general proof reaches both the reduction and the theorem that supplies its premise. It checks that the short proof reaches the one-state descent and implementation lemmas. For the separation test the script also follows references in types and definitions. The independent import check in [proof_paths.py](proof_paths.py) includes modules with no mathematical declarations.

These paths describe syntactic references. A declaration can occur without being indispensable. Only project references are shown. The [browser](ProofBrowser.html) embeds the original source files, including all three vendored modules, and uses no external resources. Run `python3 browse.py` after a successful build to regenerate the HTML and the plain text report. Use `--verify` to compare with the supplied files without rewriting them.

## Comparing the two single files with this project

In the complete workspace the sibling folder `standalone/` contains `General.lean` and `Quitting.lean`. If using the separate downloads, extract the two-proof ZIP alongside the modular Lean directory. Each single file imports only mathlib modules. Compile them separately because each has its own copy of the shared definitions. Only the modular build should be used to import both results together.

After building this library, run `bash check_single.sh` here. It builds an object file for each proof and runs [Compare.lean](Compare.lean). A separate source test, `python3 standalone.py --verify` in the complete workspace root, checks the expansion of project imports into sections without rewriting the proofs.

The compiled comparison reads the object files and checks the following.

* The single-file imports are confined to Lean's implicit `Init` and mathlib. The other proof's endpoint is absent.
* Each listed endpoint has the same theorem type and direct proof term in both builds under Lean expression equality. The comparison follows the project constants in the endpoint **types** and inspects the definitions they use. It checks 43 declaration types and 33 defining expressions for the general version, and 62 types and 48 defining expressions for the quitting version.
* In those definitions two generated proof names change when all the sections share a module. The joint law uses `SG.joint._proof_5` in place of `SG.joint._proof_3`. The quitting proof also uses `SG.Law.dirac._proof_3` in place of `SG.Law.dirac._proof_1`. These two name substitutions are explicit. The tool checks each affected helper's own type and proof term without substitutions. It also compares the endpoint proof terms without substitutions.

The comparison traces the definitions in the theorem statements. It does not compare every intermediate theorem body between the two compilations. The independent builds check those proofs separately. After building the external tools below, use `bash check_single.sh "$exporter" "$nanoda"` to repeat the comparison and the two additional external checks in one run.

## External checks

The optional checks use three additional tools at the following revisions. They do not change the Lean project or its dependencies.

* [Lean4Lean](https://github.com/digama0/lean4lean/tree/c0273e3c2de46a7de695fca618376a5b9aa84489) rechecks every project module in its imported environment. This checker is implemented in Lean and derived from the Lean kernel.
* [lean4export](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) exports the specified declarations and their dependencies in NDJSON format 3.1.0.
* [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) is a separate type checker written in Rust. Its [configuration](nanoda.json) allows only the three axioms above and makes an unlisted axiom a hard error. Underscores in the pretty-printed result suppress proof bodies and some implicit information. The proof terms are present and checked. The export includes associated inductive declarations and recursors, so its count can differ from the count in the Lean replay.

Here is a way to build the tools in a separate directory and run them from this directory. It also requires Bash and a Rust toolchain. The checked run used rustc 1.94.0.

```bash
work=$(mktemp -d)
git clone https://github.com/digama0/lean4lean.git "$work/lean4lean"
git -C "$work/lean4lean" checkout c0273e3c2de46a7de695fca618376a5b9aa84489
(cd "$work/lean4lean" && lake build lean4lean)
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover/lean4export.git "$work/lean4export"
(cd "$work/lean4export" && lake build lean4export)
git clone https://github.com/ammkrn/nanoda_lib.git "$work/nanoda"
git -C "$work/nanoda" checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
(cd "$work/nanoda" && cargo build --locked --release)
checker="$work/lean4lean/.lake/build/bin/lean4lean"
exporter="$work/lean4export/.lake/build/bin/lean4export"
nanoda="$work/nanoda/target/release/nanoda_bin"
bash external.sh "$checker" "$exporter" "$nanoda"
bash model_check.sh "$exporter" "$nanoda"
```

The second command compiles the two additional clients and exports the 13 statements in [model-targets.txt](model-targets.txt) with all dependencies. [The second configuration](model-nanoda.json) has the same axiom restrictions as the first. Nanoda printed all 13 statements and reported 45,906 declarations checked with no errors. This count overlaps with the 45,982 in the main export. The compressed download described below is the main export.

For the two separate one-file builds, [single_external.sh](single_external.sh) runs the exporter on each object file independently. It uses the main configuration with the list of declarations to print changed to the endpoints of that file. Nanoda checked 17,302 declarations for the quitting proof and 45,632 for the general proof, with no errors. The sets overlap and the counts are not additive. [SingleNanoda.txt](SingleNanoda.txt) includes the endpoint types and all three axioms for each file.

**Limitation of the extra Lean4Lean check.** Its per-module run covers every project module. An additional attempt with its `--fresh` flag failed on the built-in definition `Nat.gcd`. A separate control containing only `import Init` gave the identical failure. This check is therefore reported only in per-module mode. [Crosscheck.lean](Crosscheck.lean) was the import root for that experiment. The successful empty-environment replay uses Lean itself. The Rust checker verified the full exported dependencies separately.

To reproduce the two diagnostics in a scratch copy of the compiled project, run these commands with `checker` set as above. Each invocation of the additional checker exited with code 1 and printed `uncaught exception: (kernel) invalid form for primitive def Nat.gcd`. Both files compile in Lean itself.

```bash
printf 'import Init\n' > OnlyInit.lean
for client in OnlyInit Crosscheck; do
  lake env lean -t 0 -o ".lake/build/lib/lean/$client.olean" "$client.lean"
  lake env "$checker" --fresh "$client" || echo "Checker exited with status $?"
done
```

## Inspect the export and test rejection

The exporter and Nanoda can also be run separately. The raw export is about 327 MiB. It is reproducible from the sources and is omitted from the source archive. The digest in [Export.txt](Export.txt) identifies the export used for the recorded run. The clean build produced the same SHA-256 digest. Numeric references may be renumbered by another build.

```bash
lake env "$exporter" GameTheory -- $(cat targets.txt) > "$work/proofs.ndjson"
python3 audit_export.py < "$work/proofs.ndjson"
"$nanoda" nanoda.json < "$work/proofs.ndjson"
```

The separately supplied compressed file `lean-proofs.ndjson.zst` can be checked without installing Lean. Its compressed SHA-256 is `3142ea6839dbd6d6c79adce09dc3ac4268ebe1808dbf525942164b47aef23a3b`. With the file in this directory and the Rust checker built as above, run the commands below.

```bash
zstd -dc lean-proofs.ndjson.zst | python3 audit_export.py
zstd -dc lean-proofs.ndjson.zst | "$nanoda" nanoda.json
```

The optional negative control below deliberately substitutes the proposition for the proof of `PublicGame.existence` in a copy streamed to the checker. It leaves all other lines alone. The expected result is a failed type check. In the recorded run both the decompressor and the generator exited successfully and Nanoda rejected the changed term at a definitional equality assertion. The original export passed. The experiment tests whether the checker detects this particular change.

```bash
python3 audit_export.py --negative-control < "$work/proofs.ndjson" | "$nanoda" nanoda.json
```

## What remains a human judgement

The source types and definitions must capture the intended game. The payoff equivalences, the conditional-law check and the explicit cyclic example help a reader check that correspondence. They cannot guarantee that a reader and the author attach the same intended meaning to informal words. The proof maps in [README.md](README.md) explain the changes from the two papers. No formal verification of the English prose, the literature review or the algorithmic search claim is asserted.
