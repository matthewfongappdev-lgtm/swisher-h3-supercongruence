# Swisher's supercongruence (H.3) for primes p ≡ 1 (mod 4)

Note: [PDF](paper/Fong-Swisher-H3.pdf), [LaTeX source](paper/Fong-Swisher-H3.tex). Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. No human referee has checked the result.

**Source.** H. Swisher, *On the supercongruence conjectures of van Hamme*, Res. Math. Sci. 2 (2015), conjecture (H.3), first branch; as stated in V. J. W. Guo, *Dwork-type q-congruences through the q-Lucas theorem*, [arXiv:2310.15207](https://arxiv.org/abs/2310.15207), (1.5).

`P068.main_theorem`: for every prime p ≡ 1 (mod 4) and every r ≥ 1, Σ_{k≤(p^r−1)/2} (1/2)_k³/k!³ ≡ −Γ_p(1/4)⁴ Σ_{k≤(p^(r−1)−1)/2} (1/2)_k³/k!³ (mod p^(3r)), at Swisher's full conjectured modulus. The case r = 1 follows from Long–Ramakrishna; the best previous general result (Guo, arXiv:2310.15207) holds modulo p^(r+1). In the formal statement Γ_p(1/4) is Morita's finite product at the least positive residue of 1/4 modulo p^(3r); the file also constructs Γ_p on ℤ_p and proves that this agrees with Γ_p(1/4) to that precision. The branch p ≡ 3 (mod 4) is not covered.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P068.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P068.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/swisher-h3-supercongruence
cd swisher-h3-supercongruence
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
