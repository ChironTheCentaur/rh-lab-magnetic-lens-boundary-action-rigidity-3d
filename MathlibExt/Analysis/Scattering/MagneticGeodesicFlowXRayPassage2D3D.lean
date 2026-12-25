/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
public import MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D

/-!
# Curved 2D/3D Magnetic Geodesic Flow-Integral X-Ray Passage & Non-Vacuous Integral-Data Rigidity

This file closes the **integral-data passage** for curved magnetic X-ray tomography in 2D and 3D,
removing the assumed `C³` transport solution `u` AND the Poincaré constant `C_P` hypothesis from
`MagneticXRayRigidity3D` (`MAG3D` Rung 1) whenever `K_mag ≤ 0`:

1. **Global Curved Magnetic Geodesic Flow (`magGeodesicFlow2D`):**
   For an isothermal conformal metric `g_μ = e^{2μ} I₂` and smooth magnetic intensity `λ : ℝ² → ℝ`,
   the unit-speed magnetic geodesic vector field on `S(ℝ², g_μ) ≅ ℝ² × S¹` is
   `W_{μ,λ}(x, y, θ) = e^{-μ(x,y)} (cos θ, sin θ, -μ_x sin θ + μ_y cos θ) + (0, 0, λ(x, y))`.

2. **Exact Magnetic Flow-Integral Transport Passage
   (`magGeodesic_flow_transport_solution_of_vanishing_xray`):**
   Constructs `u(p) := χ_L(xy2 p) * ∫_0^T F(φ_t^{μ,λ}(p)) dt` satisfying `ContDiff ℝ 3 u`,
   `IsPestovAdmissible L u`, vanishing everywhere outside `(-L/2, L/2)² × ℝ`, and solving
   `magVfX μ lam u p = -F p` globally on `ℝ³`.

3. **Zero-Poincaré Integral-Data Magnetic X-Ray Solenoidal Injectivity (2D & 3D, `K_mag ≤ 0`):**
   - `magnetic_xray_injective_integral_data_2D`
   - `magnetic_xray_injective_integral_data_3D`

4. **Non-Vacuous Curved Strictly Negative Magnetic Curvature Witness (`λ ≠ 0`, `K_mag < 0`):**
   Explicitly verifies all hypotheses simultaneously for `μ_ε(x, y) = ε log(1 + x² + y²)` and
   spatially varying nonzero magnetic field `λ_c(x, y) = c / (1 + x² + y²)²`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped NNReal BigOperators RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D

namespace MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D

/-! ## Section 1: Global Curved Magnetic Geodesic Flow & Flow-Integral Transport Passage -/

section MagFlowPassage

private lemma xy2_apply_0' (p : R3) : xy2 p 0 = p 0 := rfl
private lemma xy2_apply_1' (p : R3) : xy2 p 1 = p 1 := rfl

private lemma mk3_eq_lin_mf (x y θ : ℝ) :
    mk3 x y θ = x • b3 0 + y • b3 1 + θ • b3 2 := by
  ext j; fin_cases j <;> simp [mk3, b3, EuclideanSpace.basisFun_apply]

private lemma mk2_eq_lin_mf (x y : ℝ) : mk2 x y = x • e2 0 + y • e2 1 := by
  ext j; fin_cases j <;> simp [mk2, e2]

private lemma continuous_mk3_prod_mf :
    Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
      fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 :=
    funext fun p => mk3_eq_lin_mf p.1.1 p.1.2 p.2
  rw [heq]; fun_prop

private lemma continuous_mk2_prod_mf : Continuous (fun p : ℝ × ℝ => mk2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mk2 p.1 p.2) = fun p => p.1 • e2 0 + p.2 • e2 1 :=
    funext fun p => mk2_eq_lin_mf p.1 p.2
  rw [heq]; fun_prop

/-- 2D isothermal magnetic geodesic vector field on `ℝ² × ℝ`:
`W_{μ,λ}(x, y, θ) = W_μ(x, y, θ) + (0, 0, λ(x, y))`. -/
noncomputable def magGeodesicVecField (μ lam : R2 → ℝ) (p : R3) : R3 :=
  mk3
    (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
    (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
    (Real.exp (-μ (xy2 p)) *
      (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) + lam (xy2 p))

lemma magGeodesicVecField_eq_add (μ lam : R2 → ℝ) (p : R3) :
    magGeodesicVecField μ lam p = geodesicVecField μ p + mk3 0 0 (lam (xy2 p)) := by
  ext i
  fin_cases i <;> simp [magGeodesicVecField, geodesicVecField, mk3]

lemma magGeodesicVecField_periodic (μ lam : R2 → ℝ) (p : R3) :
    magGeodesicVecField μ lam (p + mk3 0 0 (2 * Real.pi)) = magGeodesicVecField μ lam p := by
  have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
    ext j; fin_cases j <;> simp [xy2, mk2, mk3]
  rw [magGeodesicVecField_eq_add, magGeodesicVecField_eq_add, geodesicVecField_periodic, hxy]

/-- Evaluation of `fderiv ℝ u p (magGeodesicVecField μ lam p)` equals `magVfX μ lam u p`! -/
lemma fderiv_magGeodesicVecField_eq_magVfX {μ lam : R2 → ℝ} {u : R3 → ℝ} (p : R3) :
    fderiv ℝ u p (magGeodesicVecField μ lam p) = magVfX μ lam u p := by
  have hmk : mk3 0 0 (lam (xy2 p)) = (lam (xy2 p)) • b3 2 := by
    ext i; fin_cases i <;> simp [mk3, b3]
  rw [magGeodesicVecField_eq_add, hmk, map_add, map_smul, fderiv_geodesicVecField_eq_vfX]
  unfold magVfX vfV dR
  simp only [smul_eq_mul]

/-- The global magnetic geodesic flow `φ_t^{μ,λ}(p)` on `(ℝ², e^{2μ} I₂, λ)` whenever
`magGeodesicVecField μ lam` is globally bounded and globally Lipschitz. -/
noncomputable def magGeodesicFlow2D {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (magGeodesicVecField μ lam))
    (t : ℝ) (p : R3) : R3 :=
  odeGlobalFlow hM hK t p

/-- Magnetic geodesic convexity of the open square `(-a, a)²` under `magGeodesicFlow2D`. -/
def IsMagConvexSquare (a : ℝ) {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (magGeodesicVecField μ lam)) : Prop :=
  ∀ (p : R3) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ →
    |xy2 (magGeodesicFlow2D hM hK t₁ p) 0| < a → |xy2 (magGeodesicFlow2D hM hK t₁ p) 1| < a →
    |xy2 (magGeodesicFlow2D hM hK t₂ p) 0| < a → |xy2 (magGeodesicFlow2D hM hK t₂ p) 1| < a →
    |xy2 (magGeodesicFlow2D hM hK t p) 0| < a ∧ |xy2 (magGeodesicFlow2D hM hK t p) 1| < a

/-- Uniform magnetic geodesic escape time `T > 0` from `(-L/2, L/2)²` for all trajectories
starting in `[-L, L]²`. -/
def HasUniformMagEscapeTime (L T : ℝ) {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (magGeodesicVecField μ lam)) : Prop :=
  0 < T ∧ ∀ (p : R3), |p 0| ≤ L → |p 1| ≤ L → ∀ (t : ℝ), T ≤ |t| →
    ¬ (|xy2 (magGeodesicFlow2D hM hK t p) 0| < L / 2 ∧
      |xy2 (magGeodesicFlow2D hM hK t p) 1| < L / 2)

/-- **MAIN MAGNETIC GEODESIC FLOW-INTEGRAL TRANSPORT PASSAGE THEOREM:**
Given `(μ, λ)` whose magnetic geodesic vector field `W_{μ,λ}` is `IsBoundedContDiff 3` on `ℝ³`,
with magnetically convex square `(-L/2, L/2)²` and uniform escape time `T > 0`:
if `F : R3 → ℝ` is `C³`, `2π`-periodic in `θ`, supported in `(-L/2, L/2)² × ℝ`, and has
vanishing magnetic geodesic X-ray integrals
`∫ t in (-T)..T, F (magGeodesicFlow2D hM hK t p) = 0` for all `|p 0| ≤ L, |p 1| ≤ L`,
then `u(p) := boxCutoff2D hL (xy2 p) * ∫ t in 0..T, F (magGeodesicFlow2D hM hK t p)`
satisfies:
1. `ContDiff ℝ 3 u`,
2. `IsPestovAdmissible L u`,
3. `∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0`,
4. `∀ p : R3, magVfX μ lam u p = -F p` globally on all of `ℝ³`. -/
theorem magGeodesic_flow_transport_solution_of_vanishing_xray
    {L T : ℝ} (hL : 0 < L) {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hK : LipschitzWith K (magGeodesicVecField μ lam))
    (hW_c3 : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquare (L / 2) hM hK)
    (hesc : HasUniformMagEscapeTime L T hM hK)
    {F : R3 → ℝ} (hF : ContDiff ℝ 3 F)
    (hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p)
    (hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, F (magGeodesicFlow2D hM hK t p) = 0) :
    ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
      (∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0) ∧
      (∀ p : R3, magVfX μ lam u p = -F p) := by
  have hflow_c3 : ContDiff ℝ 3 (fun q : R3 × ℝ => magGeodesicFlow2D hM hK q.2 q.1) :=
    odeGlobalFlow_contDiff 3 (by norm_num) hW_c3 hM hK
  let u₀ : R3 → ℝ := fun p => ∫ t in (0 : ℝ)..T, F (magGeodesicFlow2D hM hK t p)
  let u : R3 → ℝ := fun p => boxCutoff2D hL (xy2 p) * u₀ p
  have hu₀_c3 : ContDiff ℝ 3 u₀ :=
    (hF.comp hflow_c3).parametric_intervalIntegral
  have hu_c3 : ContDiff ℝ 3 u :=
    (((contDiff_boxCutoff2D hL).of_le (by simp)).comp (contDiff_xy2.of_le le_top)).mul hu₀_c3
  have hu₀_per : ∀ p : R3, u₀ (p + mk3 0 0 (2 * Real.pi)) = u₀ p := fun p => by
    dsimp only [u₀]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hshift : magGeodesicFlow2D hM hK t (p + mk3 0 0 (2 * Real.pi)) =
        magGeodesicFlow2D hM hK t p + mk3 0 0 (2 * Real.pi) :=
      odeGlobalFlow_add_const hM hK (magGeodesicVecField_periodic μ lam) t p
    rw [hshift, hF_per]
  have hu_per : ∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ) := fun x y θ => by
    have hadd : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    have hxy : xy2 (mk3 x y (θ + 2 * Real.pi)) = xy2 (mk3 x y θ) := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    dsimp only [u]
    rw [hxy, hadd, hu₀_per]
  have hu₀_zero_shell : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u₀ p = 0 := by
    intro p hp0 hp1 hp_out
    by_cases hpos : ∃ t₂ : ℝ, 0 < t₂ ∧
        (|xy2 (magGeodesicFlow2D hM hK t₂ p) 0| < L / 2 ∧
          |xy2 (magGeodesicFlow2D hM hK t₂ p) 1| < L / 2)
    · obtain ⟨t₂, ht₂_pos, ht₂_in0, ht₂_in1⟩ := hpos
      have hneg_out : ∀ t₁ : ℝ, t₁ ≤ 0 →
          ¬ (|xy2 (magGeodesicFlow2D hM hK t₁ p) 0| < L / 2 ∧
            |xy2 (magGeodesicFlow2D hM hK t₁ p) 1| < L / 2) := by
        intro t₁ ht₁ ⟨hin0, hin1⟩
        have hmid := hconv p t₁ t₂ 0 ht₁ ht₂_pos.le hin0 hin1 ht₂_in0 ht₂_in1
        rw [magGeodesicFlow2D, odeGlobalFlow_zero] at hmid
        exact hp_out ⟨hmid.1, hmid.2⟩
      have hint_neg : ∫ t in (-T)..(0 : ℝ), F (magGeodesicFlow2D hM hK t p) = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (by linarith [hesc.1])] at ht
        exact hF_supp _ (hneg_out t ht.2)
      have hcont_t : Continuous (fun t : ℝ => F (magGeodesicFlow2D hM hK t p)) :=
        hF.continuous.comp
          ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_t.intervalIntegrable (μ := volume) (-T) 0)
        (hcont_t.intervalIntegrable (μ := volume) 0 T)
      rw [hint_neg, zero_add, hxray p hp0 hp1] at hadd
      exact hadd
    · push Not at hpos
      dsimp only [u₀]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hesc.1.le] at ht
      by_cases ht0 : t = 0
      · subst ht0; rw [magGeodesicFlow2D, odeGlobalFlow_zero]; exact hF_supp p hp_out
      · exact hF_supp _ (fun ⟨h0, h1⟩ =>
          not_le_of_gt (by simpa [xy2_apply_1'] using h1)
            (hpos t (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (by simpa [xy2_apply_0'] using h0)))
  have hu_zero_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0 := by
    intro p hp_out
    dsimp only [u]
    by_cases hbox : |p 0| ≤ L ∧ |p 1| ≤ L
    · rw [hu₀_zero_shell p hbox.1 hbox.2 hp_out, mul_zero]
    · rw [not_and_or, not_le, not_le] at hbox
      rw [boxCutoff2D_eq_zero hL (hbox.imp le_of_lt le_of_lt), zero_mul]
  have hadm : IsPestovAdmissible L u := by
    refine ⟨hu_per, fun y θ => ⟨?_, ?_⟩, fun x θ => ⟨?_, ?_⟩⟩
    · exact hu_zero_out (mk3 (L / 2) y θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 (-L / 2) y θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (L / 2) θ) (by simp [mk3, abs_of_pos (half_pos hL)])
    · exact hu_zero_out (mk3 x (-L / 2) θ) (by simp [mk3, neg_div, abs_of_pos (half_pos hL)])
  have htrans : ∀ p : R3, magVfX μ lam u p = -F p := by
    intro p
    by_cases hin : |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2
    · have hev : u =ᶠ[𝓝 p] u₀ := by
        let U : Set R3 := {q : R3 | |q 0| < 3 * L / 4 ∧ |q 1| < 3 * L / 4}
        have hU_open : IsOpen U :=
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
            continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
            continuous_const)
        have hpU : p ∈ U := ⟨by linarith [hin.1], by linarith [hin.2]⟩
        filter_upwards [hU_open.mem_nhds hpU] with q hq
        dsimp only [u]
        rw [boxCutoff2D_eq_one hL hq.1.le hq.2.le, one_mul]
      rw [← fderiv_magGeodesicVecField_eq_magVfX, hev.fderiv_eq]
      have h1 : HasDerivAt (fun s : ℝ => u₀ (magGeodesicFlow2D hM hK s p))
          (fderiv ℝ u₀ p (magGeodesicVecField μ lam p)) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => magGeodesicFlow2D hM hK s p)
            (magGeodesicVecField μ lam p) 0 := by
          have hd0 := odeGlobalFlow_hasDerivAt hM hK p 0
          rw [odeGlobalFlow_zero] at hd0
          exact hd0
        have hfd : HasFDerivAt u₀ (fderiv ℝ u₀ p) (magGeodesicFlow2D hM hK 0 p) := by
          rw [magGeodesicFlow2D, odeGlobalFlow_zero]
          exact (hu₀_c3.differentiable (by norm_num) p).hasFDerivAt
        have hfun : (fun s : ℝ => u₀ (magGeodesicFlow2D hM hK s p)) =
            u₀ ∘ (fun s => magGeodesicFlow2D hM hK s p) := rfl
        rw [hfun]; exact hfd.comp_hasDerivAt 0 h0
      have hshift : (fun s : ℝ => u₀ (magGeodesicFlow2D hM hK s p)) =
          fun s : ℝ => ∫ τ in s..(T + s), F (magGeodesicFlow2D hM hK τ p) := by
        funext s; dsimp only [u₀]
        have heq : (fun t : ℝ => F (magGeodesicFlow2D hM hK t (magGeodesicFlow2D hM hK s p))) =
            fun t : ℝ => F (magGeodesicFlow2D hM hK (t + s) p) := by
          funext t; simp only [magGeodesicFlow2D, ← odeGlobalFlow_add]
        rw [heq, intervalIntegral.integral_comp_add_right
          (f := fun τ => F (magGeodesicFlow2D hM hK τ p)) s, zero_add]
      have hcont_τ : Continuous (fun τ : ℝ => F (magGeodesicFlow2D hM hK τ p)) :=
        hF.continuous.comp
          ((odeGlobalFlow_continuous hM hK).comp (continuous_const.prodMk continuous_id))
      have h2 : HasDerivAt (fun s : ℝ => ∫ τ in s..(T + s), F (magGeodesicFlow2D hM hK τ p))
          (F (magGeodesicFlow2D hM hK T p) - F p) 0 := by
        have hsplit : (fun s : ℝ => ∫ τ in s..(T + s), F (magGeodesicFlow2D hM hK τ p)) =
            fun s : ℝ => (∫ τ in (0 : ℝ)..(T + s), F (magGeodesicFlow2D hM hK τ p)) -
              (∫ τ in (0 : ℝ)..s, F (magGeodesicFlow2D hM hK τ p)) := by
          funext s
          have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hcont_τ.intervalIntegrable (μ := volume) 0 s)
            (hcont_τ.intervalIntegrable (μ := volume) s (T + s))
          linarith
        rw [hsplit]
        have hd_top : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..(T + s),
            F (magGeodesicFlow2D hM hK τ p)) (F (magGeodesicFlow2D hM hK T p)) 0 := by
          have hftc : HasDerivAt
              (fun w : ℝ => ∫ x in (0 : ℝ)..w, F (magGeodesicFlow2D hM hK x p))
              (F (magGeodesicFlow2D hM hK (T + 0) p)) (T + 0) :=
            intervalIntegral.integral_hasDerivAt_right
              (hcont_τ.intervalIntegrable 0 (T + 0))
              (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 (T + 0)))
              hcont_τ.continuousAt
          have ha := hftc.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add T)
          simpa [Function.comp_def] using ha
        have hd_bot : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..s,
            F (magGeodesicFlow2D hM hK τ p)) (F p) 0 := by
          have ha := intervalIntegral.integral_hasDerivAt_right
            (hcont_τ.intervalIntegrable 0 0)
            (hcont_τ.stronglyMeasurableAtFilter volume (𝓝 0))
            hcont_τ.continuousAt
          simpa [magGeodesicFlow2D, odeGlobalFlow_zero] using ha
        exact hd_top.fun_sub hd_bot
      rw [hshift] at h1
      have heq_d := h1.unique h2
      have hFT : F (magGeodesicFlow2D hM hK T p) = 0 :=
        hF_supp _ (hesc.2 p (by linarith [hin.1]) (by linarith [hin.2]) T
          (by rw [abs_of_pos hesc.1]))
      linarith
    · rw [not_and_or, not_le, not_le] at hin
      let V : Set R3 := {q : R3 | L / 2 < |q 0| ∨ L / 2 < |q 1|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
      have hev : u =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_open.mem_nhds hin] with q hq
        refine hu_zero_out q fun ⟨h0, h1⟩ => ?_
        rcases hq with hq0 | hq1 <;> linarith
      have h0c : (0 : R3 → ℝ) = Function.const R3 (0 : ℝ) := rfl
      rw [← fderiv_magGeodesicVecField_eq_magVfX, hev.fderiv_eq, h0c, fderiv_const]
      have hFp : F p = 0 := hF_supp p fun ⟨h0, h1⟩ => by
        rcases hin with h0' | h1' <;> linarith
      simp [hFp]
  exact ⟨u, hu_c3, hadm, hu_zero_out, htrans⟩

end MagFlowPassage

/-! ## Section 2: Zero-Poincaré Integral-Data Magnetic X-Ray Injectivity (2D & 3D, `K_mag ≤ 0`) -/

section MagIntegralDataInjectivity

private lemma oneFormEval_contDiff3 {μ α₀ α₁ : R2 → ℝ}
    (hμ : ContDiff ℝ 3 μ) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁) :
    ContDiff ℝ 3 (oneFormEval μ α₀ α₁) := by
  have hE : ContDiff ℝ 3 (fun p : R3 => Real.exp (-μ (xy2 p))) :=
    ((hμ.comp (contDiff_xy2.of_le le_top)).neg).exp
  have hc : ContDiff ℝ 3 (fun p : R3 => Real.cos (p 2)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  have hs : ContDiff ℝ 3 (fun p : R3 => Real.sin (p 2)) :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
  exact hE.mul (((hα₀.comp (contDiff_xy2.of_le le_top)).mul hc).add
    ((hα₁.comp (contDiff_xy2.of_le le_top)).mul hs))

private lemma oneFormEval_periodic (μ α₀ α₁ : R2 → ℝ) (p : R3) :
    oneFormEval μ α₀ α₁ (p + mk3 0 0 (2 * Real.pi)) = oneFormEval μ α₀ α₁ p := by
  have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
    ext j; fin_cases j <;> simp [xy2, mk2, mk3]
  have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
  unfold oneFormEval
  rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma vfV_eq_zero_outside {L : ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0)
    {p : R3} (hp : ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2)) :
    vfV u p = 0 := by
  have hline : HasDerivAt (fun t : ℝ => p + t • b3 2) (b3 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add p
  have hfd : HasFDerivAt u (fderiv ℝ u (p + (0 : ℝ) • b3 2)) (p + (0 : ℝ) • b3 2) :=
    (hu.differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => u (p + t • b3 2)) (vfV u p) 0 := by
    have hc := hfd.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, vfV, dR] using hc
  have hconst : (fun t : ℝ => u (p + t • b3 2)) = fun _ => (0 : ℝ) := funext fun t => by
    apply hu_out
    have h0 : (p + t • b3 2) 0 = p 0 := by simp [b3]
    have h1' : (p + t • b3 2) 1 = p 1 := by simp [b3]
    rwa [h0, h1']
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private lemma eq_zero_on_Icc_of_int_zero_mf {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_c : Continuous g) (hg_nn : ∀ t, 0 ≤ g t)
    (hzero : ∫ t in a..b, g t = 0) :
    ∀ t ∈ Set.Icc a b, g t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_c.continuousAt (g t / 2) (half_pos hpos)
  let c := max a (t - δ / 2)
  let d := min b (t + δ / 2)
  have hcd : c < d := by
    have h1 : a < b := hab
    have h2 : a < t + δ / 2 := by linarith [ht.1]
    have h3 : t - δ / 2 < b := by linarith [ht.2]
    have h4 : t - δ / 2 < t + δ / 2 := by linarith
    exact lt_min (max_lt h1 h3) (max_lt h2 h4)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hlo : ∀ s ∈ Set.Icc c d, g t / 2 ≤ g s := fun s hs => by
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hc2 : t - δ / 2 ≤ c := le_max_right _ _
      have hd2 : d ≤ t + δ / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2]
    have hclose := hball hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have h1 : 0 ≤ ∫ s in a..c, g s :=
    intervalIntegral.integral_nonneg hac fun s _ => hg_nn s
  have h2 : (d - c) * (g t / 2) ≤ ∫ s in c..d, g s := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) hcd.le
      intervalIntegrable_const (hg_c.intervalIntegrable c d) hlo
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm
  have h3 : 0 ≤ ∫ s in d..b, g s :=
    intervalIntegral.integral_nonneg hdb fun s _ => hg_nn s
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg_c.intervalIntegrable a c) (hg_c.intervalIntegrable c d)
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg_c.intervalIntegrable a d) (hg_c.intervalIntegrable d b)
  have hpos_int : 0 < (d - c) * (g t / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hpos)
  linarith

private lemma smNormSq_eq_zero_imp_zero_mf {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {g : R3 → ℝ} (hg : Continuous g) (hzero : smNormSq L μ g = 0) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, g (mk3 x y θ) = 0 := by
  have hF_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      g (mk3 p.1.1 p.1.2 p.2) * g (mk3 p.1.1 p.1.2 p.2) * Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
    ((hg.comp continuous_mk3_prod_mf).mul (hg.comp continuous_mk3_prod_mf)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (hμ.comp (continuous_mk2_prod_mf.comp continuous_fst))))
  have hIθ_c : Continuous (fun q : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
      g (mk3 q.1 q.2 θ) * g (mk3 q.1 q.2 θ) * Real.exp (2 * μ (mk2 q.1 q.2))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_c (-Real.pi) Real.pi
  have hIy_c : Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIθ_c (-L / 2) (L / 2)
  have hIy_nn : ∀ x : ℝ, 0 ≤ ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun x =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
        mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hx0 := eq_zero_on_Icc_of_int_zero_mf (by linarith : -L / 2 < L / 2) hIy_c hIy_nn hzero
  intro x hx y hy θ hθ
  have hIθ_xc : Continuous (fun y : ℝ => ∫ θ in (-Real.pi)..Real.pi,
      g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    hIθ_c.comp (continuous_const.prodMk continuous_id)
  have hIθ_nn : ∀ y : ℝ, 0 ≤ ∫ θ in (-Real.pi)..Real.pi,
      g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun y =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hy0 := eq_zero_on_Icc_of_int_zero_mf (by linarith : -L / 2 < L / 2) hIθ_xc hIθ_nn (hx0 x hx)
  have hθ_c : Continuous (fun θ : ℝ =>
      g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    hF_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
  have hθ_nn : ∀ θ : ℝ, 0 ≤ g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun _ =>
    mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hval0 := eq_zero_on_Icc_of_int_zero_mf (by linarith [Real.pi_pos]) hθ_c hθ_nn (hy0 y hy) θ hθ
  have hsq0 : g (mk3 x y θ) * g (mk3 x y θ) = 0 :=
    (mul_eq_zero.mp hval0).resolve_right (Real.exp_pos _).ne'
  exact mul_self_eq_zero.mp hsq0

private lemma smWeightedSq_nonpos_of_nonpos_mf {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ}
    {w f : R3 → ℝ}
    (hle : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, w (mk3 x y θ) ≤ 0) :
    smWeightedSq L μ w f ≤ 0 := by
  unfold smWeightedSq
  have hnn : ∀ a b : ℝ, a ≤ b → ∀ g : ℝ → ℝ, (∀ t ∈ Set.Icc a b, g t ≤ 0) →
      ∫ t in a..b, g t ≤ 0 := fun a b hab g hg => by
    have h := intervalIntegral.integral_nonneg (μ := volume) hab (f := fun t => -g t) fun t ht =>
      neg_nonneg.mpr (hg t ht)
    rw [intervalIntegral.integral_neg] at h; linarith
  refine hnn (-L / 2) (L / 2) (by linarith) _ fun x hx =>
    hnn (-L / 2) (L / 2) (by linarith) _ fun y hy =>
      hnn (-Real.pi) Real.pi (by linarith [Real.pi_pos]) _ fun θ hθ => ?_
  rw [mul_assoc (w (mk3 x y θ))]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (hle x hx y hy θ hθ) (mul_self_nonneg _))
    (Real.exp_pos _).le

/-- **Zero-Poincaré Escape Reduction (`K_mag ≤ 0`):**
If `u` is `C³`, `IsPestovAdmissible L u`, vanishes outside `(-L/2, L/2)² × ℝ`, and solves
`magVfX μ lam u = -(f + α)` under `K_mag ≤ 0` with uniform escape time `T`, then `vfV u = 0`
identically on `[-L/2, L/2]² × ℝ` (so `smNormSq L μ (vfV u) = 0`, discharging `hpoinV` with
`κ = 0, C_P = 0` automatically!). -/
lemma vfV_eq_zero_of_nonpos_magCurv_escape
    {L T : ℝ} (hL : 0 < L) {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hesc : HasUniformMagEscapeTime L T hM hKLip)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hu_out : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → u p = 0)
    {f : R2 → ℝ} (hf : ContDiff ℝ 1 f)
    {α₀ α₁ : R2 → ℝ} (hα₀ : ContDiff ℝ 2 α₀) (hα₁ : ContDiff ℝ 2 α₁)
    (htrans : ∀ p : R3, magVfX μ lam u p = -(f (xy2 p) + oneFormEval μ α₀ α₁ p)) :
    smNormSq L μ (vfV u) = 0 := by
  have hid := magnetic_xray_exact_energy_identity_2D L hμ hlam hu hadm hf hα₀ hα₁
    (r := fun _ => (0 : ℝ)) contDiff_const (fun _ _ _ => rfl)
    (fun p => by rw [htrans p, add_zero])
  have hVr0 : smNormSq L μ (vfV (fun _ : R3 => (0 : ℝ))) = 0 := by
    unfold smNormSq smInner vfV dR
    have h0 : ∀ p : R3, fderiv ℝ (fun _ : R3 => (0 : ℝ)) p (b3 2) = 0 := fun _ => by simp
    simp_rw [h0]; simp
  have hKnp : smWeightedSq L μ (magCurv2D μ lam) (vfV u) ≤ 0 :=
    smWeightedSq_nonpos_of_nonpos_mf hL hK
  have hnn1 : 0 ≤ smNormSq L μ (magVfX μ lam (vfV u)) := by
    unfold smNormSq smInner
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ =>
          mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hnn2 : 0 ≤ smNormSq L μ (fun p => f (xy2 p) - (0 : ℝ)) := by
    unfold smNormSq smInner
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
      intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ =>
          mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  have hXVu0 : smNormSq L μ (magVfX μ lam (vfV u)) = 0 := by linarith
  have hVu_cd : ContDiff ℝ 2 (vfV u) := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (m := (2 : ℕ∞)) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp h1
  have hXVu_cont : Continuous (magVfX μ lam (vfV u)) := by
    have heq : magVfX μ lam (vfV u) = fun p => fderiv ℝ (vfV u) p (magGeodesicVecField μ lam p) :=
      funext fun p => (fderiv_magGeodesicVecField_eq_magVfX p).symm
    rw [heq]
    have hfd : Continuous (fderiv ℝ (vfV u)) :=
      (hVu_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuous
    exact isBoundedBilinearMap_apply.continuous.comp (hfd.prodMk hKLip.continuous)
  have hXVu_box := smNormSq_eq_zero_imp_zero_mf hL hμ.continuous hXVu_cont hXVu0
  -- Extend `magVfX μ lam (vfV u) p = 0` to ALL `p : R3` (periodicity in θ + vanishing outside box):
  have hVu_per : ∀ p : R3, vfV u (p + mk3 0 0 (2 * Real.pi)) = vfV u p := fun p => by
    have hshift : (fun z : R3 => u (z + mk3 0 0 (2 * Real.pi))) = u := funext fun z => by
      have hz : z = mk3 (z 0) (z 1) (z 2) := by ext k; fin_cases k <;> rfl
      have hadd : z + mk3 0 0 (2 * Real.pi) = mk3 (z 0) (z 1) (z 2 + 2 * Real.pi) := by
        ext k; fin_cases k <;> simp [mk3]
      rw [hadd, hadm.1 (z 0) (z 1) (z 2), ← hz]
    have hfd : fderiv ℝ u (p + mk3 0 0 (2 * Real.pi)) = fderiv ℝ u p := by
      have h1 := ((hu.differentiable (by norm_num) (p + mk3 0 0 (2 * Real.pi))).hasFDerivAt.comp p
        ((hasFDerivAt_id p).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
      have hcomp : u ∘ (fun z : R3 => id z + mk3 0 0 (2 * Real.pi)) = u := hshift
      rw [hcomp] at h1
      simpa using h1.symm
    unfold vfV dR; rw [hfd]
  have hXVu_per : ∀ p : R3,
      magVfX μ lam (vfV u) (p + mk3 0 0 (2 * Real.pi)) = magVfX μ lam (vfV u) p := fun p => by
    rw [← fderiv_magGeodesicVecField_eq_magVfX, ← fderiv_magGeodesicVecField_eq_magVfX,
      magGeodesicVecField_periodic]
    have hfd : fderiv ℝ (vfV u) (p + mk3 0 0 (2 * Real.pi)) = fderiv ℝ (vfV u) p := by
      have h1 := ((hVu_cd.differentiable (by norm_num)
        (p + mk3 0 0 (2 * Real.pi))).hasFDerivAt.comp p
        ((hasFDerivAt_id p).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
      have hcomp : vfV u ∘ (fun z : R3 => id z + mk3 0 0 (2 * Real.pi)) = vfV u := funext hVu_per
      rw [hcomp] at h1
      simpa using h1.symm
    rw [hfd]
  have hXVu_all : ∀ p : R3, magVfX μ lam (vfV u) p = 0 := by
    intro p
    by_cases hin : |p 0| ≤ L / 2 ∧ |p 1| ≤ L / 2
    · have hper_z : ∀ k : ℤ, magVfX μ lam (vfV u) (p + mk3 0 0 (k * (2 * Real.pi))) =
          magVfX μ lam (vfV u) p := fun k => by
        induction k using Int.induction_on with
        | zero =>
          have h0 : p + mk3 0 0 (((0 : ℤ) : ℝ) * (2 * Real.pi)) = p := by
            ext j; fin_cases j <;> simp [mk3]
          rw [h0]
        | succ n ih =>
          have hstep : p + mk3 0 0 ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
              (p + mk3 0 0 (((n : ℤ) : ℝ) * (2 * Real.pi))) + mk3 0 0 (2 * Real.pi) := by
            ext j; fin_cases j <;> simp [mk3]; ring
          rw [hstep, hXVu_per, ih]
        | pred n ih =>
          have hstep : (p + mk3 0 0 (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) +
              mk3 0 0 (2 * Real.pi) =
              p + mk3 0 0 (((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by
            ext j; fin_cases j <;> simp [mk3]; ring
          rw [← ih, ← hstep, hXVu_per]
      let k : ℤ := -⌊(p 2 + Real.pi) / (2 * Real.pi)⌋
      have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
      have hθ_mem : p 2 + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (-Real.pi) Real.pi := by
        have hfl := Int.floor_le ((p 2 + Real.pi) / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one ((p 2 + Real.pi) / (2 * Real.pi))
        have h1 : (⌊(p 2 + Real.pi) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ p 2 + Real.pi :=
          (le_div_iff₀ h2pi).mp hfl
        have h2 : p 2 + Real.pi < ((⌊(p 2 + Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ h2pi).mp hlt
        dsimp only [k]; push_cast
        constructor <;> linarith
      have hp_eq : p + mk3 0 0 ((k : ℝ) * (2 * Real.pi)) =
          mk3 (p 0) (p 1) (p 2 + (k : ℝ) * (2 * Real.pi)) := by
        ext j; fin_cases j <;> simp [mk3]
      rw [← hper_z k, hp_eq]
      exact hXVu_box (p 0) ⟨by linarith [(abs_le.mp hin.1).1], (abs_le.mp hin.1).2⟩
        (p 1) ⟨by linarith [(abs_le.mp hin.2).1], (abs_le.mp hin.2).2⟩ _ hθ_mem
    · rw [not_and_or, not_le, not_le] at hin
      let V : Set R3 := {q : R3 | L / 2 < |q 0| ∨ L / 2 < |q 1|}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).union
        (isOpen_lt continuous_const
          (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous))
      have hev : vfV u =ᶠ[𝓝 p] 0 := by
        filter_upwards [hV_open.mem_nhds hin] with q hq
        exact vfV_eq_zero_outside (hu.of_le (by norm_num)) hu_out fun ⟨h0, h1⟩ => by
          rcases hq with hq0 | hq1 <;> linarith
      have h0c : (0 : R3 → ℝ) = Function.const R3 (0 : ℝ) := rfl
      rw [← fderiv_magGeodesicVecField_eq_magVfX, hev.fderiv_eq, h0c, fderiv_const]
      simp
  -- Integrate along escaping magnetic geodesic from `t = 0` to `t = T` to get `vfV u p = 0`!
  have hVu_zero : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, vfV u (mk3 x y θ) = 0 := by
    intro x hx y hy θ _
    let p := mk3 x y θ
    let g : ℝ → ℝ := fun t => vfV u (magGeodesicFlow2D hM hKLip t p)
    have hgd : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
      have h0 := odeGlobalFlow_hasDerivAt hM hKLip p t
      have hfd := (hVu_cd.differentiable (by norm_num)
        (magGeodesicFlow2D hM hKLip t p)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt t h0
      have hfun : g = vfV u ∘ (fun s => magGeodesicFlow2D hM hKLip s p) := rfl
      rw [hfun]
      refine hc.congr_deriv ?_
      dsimp only [magGeodesicFlow2D]
      rw [fderiv_magGeodesicVecField_eq_magVfX, hXVu_all]
    have hconst : g 0 = g T := is_const_of_deriv_eq_zero
      (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv) 0 T
    have hg0 : g 0 = vfV u p := by dsimp only [g, magGeodesicFlow2D]; rw [odeGlobalFlow_zero]
    have hgT : g T = 0 := by
      refine vfV_eq_zero_outside (hu.of_le (by norm_num)) hu_out ?_
      have hp0 : |p 0| ≤ L := by
        have hax : |x| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        change |x| ≤ L; linarith
      have hp1 : |p 1| ≤ L := by
        have hay : |y| ≤ L / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        change |y| ≤ L; linarith
      exact hesc.2 p hp0 hp1 T (by rw [abs_of_pos hesc.1])
    linarith
  unfold smNormSq smInner
  have hzero_x : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        vfV u (mk3 x y θ) * vfV u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) = 0 := fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx
    refine (intervalIntegral.integral_congr fun y hy => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith)] at hy
    refine (intervalIntegral.integral_congr fun θ hθ => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    rw [hVu_zero x hx y hy θ hθ]; ring
  exact (intervalIntegral.integral_congr hzero_x).trans intervalIntegral.integral_zero

/-- **True Integral-Data Curved 2D Magnetic X-Ray Solenoidal Injectivity (`K_mag ≤ 0`):**
NO assumed transport solution `u` AND NO assumed Poincaré constant `C_P`!
If a compactly supported `C³` scalar–1-form pair `(f, α₀, α₁)` on `(-L/2, L/2)²` has vanishing
curved magnetic geodesic X-ray integrals
`∫_{-T}^T (f + α)(φ_t^{μ,λ}(p)) dt = 0` on a magnetically convex square with `K_mag ≤ 0` and
uniform escape time `T`, then `f = 0` everywhere on `[-L/2, L/2]²` AND `α = d u₀` for a `C³`
potential `u₀` vanishing on `∂([-L/2, L/2]²)`! -/
theorem magnetic_xray_injective_integral_data_2D
    {L T : ℝ} (hL : 0 < L) {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ 0)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hW_c3 : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquare (L / 2) hM hKLip)
    (hesc : HasUniformMagEscapeTime L T hM hKLip)
    {f α₀ α₁ : R2 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ α₀ q = 0 ∧ α₁ q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, (f (xy2 (magGeodesicFlow2D hM hKLip t p)) +
        oneFormEval μ α₀ α₁ (magGeodesicFlow2D hM hKLip t p)) = 0) :
    ∃ u₀ : R2 → ℝ, ContDiff ℝ 3 u₀ ∧
      (∀ y, u₀ (mk2 (L / 2) y) = 0 ∧ u₀ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, u₀ (mk2 x (L / 2)) = 0 ∧ u₀ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 u₀ (mk2 x y) ∧
        α₁ (mk2 x y) = d2 1 u₀ (mk2 x y) := by
  let F : R3 → ℝ := fun p => f (xy2 p) + oneFormEval μ α₀ α₁ p
  have hF : ContDiff ℝ 3 F :=
    (hf.comp (contDiff_xy2.of_le le_top)).add (oneFormEval_contDiff3 hμ hα₀ hα₁)
  have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
    dsimp only [F]
    have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    rw [hxy, oneFormEval_periodic]
  have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp => by
    obtain ⟨hf0, hα0, hα1⟩ := hsupp (xy2 p) hp
    simp [F, oneFormEval, hf0, hα0, hα1]
  obtain ⟨u, hu, hadm, hu_out, htrans⟩ :=
    magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW_c3 hconv hesc
      hF hF_per hF_supp hxray
  have hVu0 := vfV_eq_zero_of_nonpos_magCurv_escape hL hμ hlam hK hM hKLip hesc hu hadm hu_out
    (hf.of_le (by norm_num)) (hα₀.of_le (by norm_num)) (hα₁.of_le (by norm_num)) htrans
  have hres := magnetic_xray_solenoidal_injective_2D hL le_rfl le_rfl
    (by norm_num : (0 : ℝ) * 0 < 1)
    hμ hlam hK hu hadm (by rw [hVu0]; simp) (hf.of_le (by norm_num))
    (hα₀.of_le (by norm_num)) (hα₁.of_le (by norm_num)) htrans
  exact ⟨fun q => -u (mk3 (q 0) (q 1) 0), hres⟩

/-- **True Integral-Data Curved 3D Magnetic X-Ray Solenoidal Injectivity (`K_mag ≤ 0`):**
NO assumed transport solutions `uZ, uX` AND NO assumed Poincaré constant `C_P`!
Given a compactly supported `C³` scalar–1-form pair `(f, α₀, α₁, α₂)` on `(-L/2, L/2)³` whose
curved magnetic geodesic X-ray integrals vanish on every horizontal (`z`-slice) and vertical
(`x`-slice) 2D magnetic surface with `K_mag ≤ 0`, we recover `f = 0` everywhere on `[-L/2, L/2]³`
AND a single global 3D potential `ψ` vanishing on all 6 boundary faces with `∇ψ = (α₀, α₁, α₂)`! -/
theorem magnetic_xray_injective_integral_data_3D
    {L T : ℝ} (hL : 0 < L)
    {f α₀ α₁ α₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀)
    (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      f p = 0 ∧ α₀ p = 0 ∧ α₁ p = 0 ∧ α₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ 0) ∧
      ∃ (M K : ℝ≥0) (hM : ∀ p, ‖magGeodesicVecField (μZ z) (lamZ z) p‖ ≤ M)
        (hKLip : LipschitzWith K (magGeodesicVecField (μZ z) (lamZ z))),
        IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
        IsMagConvexSquare (L / 2) hM hKLip ∧
        HasUniformMagEscapeTime L T hM hKLip ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∫ t in (-T)..T, (f (mk3 (xy2 (magGeodesicFlow2D hM hKLip t p) 0)
            (xy2 (magGeodesicFlow2D hM hKLip t p) 1) z) +
            oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z))
              (fun q => α₁ (mk3 (q 0) (q 1) z)) (magGeodesicFlow2D hM hKLip t p)) = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ 0) ∧
      ∃ (M K : ℝ≥0) (hM : ∀ p, ‖magGeodesicVecField (μX x) (lamX x) p‖ ≤ M)
        (hKLip : LipschitzWith K (magGeodesicVecField (μX x) (lamX x))),
        IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
        IsMagConvexSquare (L / 2) hM hKLip ∧
        HasUniformMagEscapeTime L T hM hKLip ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∫ t in (-T)..T, (f (mk3 x (xy2 (magGeodesicFlow2D hM hKLip t p) 0)
            (xy2 (magGeodesicFlow2D hM hKLip t p) 1)) +
            oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
              (fun q => α₂ (mk3 x (q 0) (q 1))) (magGeodesicFlow2D hM hKLip t p)) = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧
        HasDerivAt (fun s => ψ (mk3 s y z)) (α₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (α₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z)) (Set.Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  have hlinZ : ∀ z : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 (q 0) (q 1) z) := fun z => by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) z) = fun q => q 0 • b3 0 + q 1 • b3 1 + z • b3 2 :=
      funext fun q => mk3_eq_lin_mf _ _ _
    rw [heq]
    exact ((((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      contDiff_const).of_le le_top
  have hlinX : ∀ x : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 x (q 0) (q 1)) := fun x => by
    have heq : (fun q : R2 => mk3 x (q 0) (q 1)) = fun q => x • b3 0 + q 0 • b3 1 + q 1 • b3 2 :=
      funext fun q => mk3_eq_lin_mf _ _ _
    rw [heq]
    exact (((contDiff_const.add
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))).of_le le_top
  have hZ_ex : ∀ z : ℝ, z ∈ Set.Icc (-L / 2) (L / 2) →
      ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
        smNormSq L (μZ z) (vfV u) ≤ (0 : ℝ) * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV u)) ∧
        ∀ p : R3, magVfX (μZ z) (lamZ z) u p =
          -(f (mk3 (p 0) (p 1) z) +
            oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z))
              (fun q => α₁ (mk3 (q 0) (q 1) z)) p) := by
    intro z hz
    obtain ⟨hμz, hlamz, hKz, M, K, hM, hKLip, hW, hconv, hesc, hxray⟩ := hZ z hz
    let fz : R2 → ℝ := fun q => f (mk3 (q 0) (q 1) z)
    let a0z : R2 → ℝ := fun q => α₀ (mk3 (q 0) (q 1) z)
    let a1z : R2 → ℝ := fun q => α₁ (mk3 (q 0) (q 1) z)
    let Fz : R3 → ℝ := fun p => fz (xy2 p) + oneFormEval (μZ z) a0z a1z p
    have hFz : ContDiff ℝ 3 Fz :=
      ((hf.comp (hlinZ z)).comp (contDiff_xy2.of_le le_top)).add
        (oneFormEval_contDiff3 hμz (hα₀.comp (hlinZ z)) (hα₁.comp (hlinZ z)))
    have hFz_per : ∀ p : R3, Fz (p + mk3 0 0 (2 * Real.pi)) = Fz p := fun p => by
      dsimp only [Fz]
      have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
        ext j; fin_cases j <;> simp [xy2, mk2, mk3]
      rw [hxy, oneFormEval_periodic]
    have hFz_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → Fz p = 0 := fun p hp => by
      have h3 : ¬ (|mk3 (p 0) (p 1) z 0| < L / 2 ∧ |mk3 (p 0) (p 1) z 1| < L / 2 ∧
          |mk3 (p 0) (p 1) z 2| < L / 2) := fun ⟨h0, h1, _⟩ => hp ⟨h0, h1⟩
      obtain ⟨hf0, hα0, hα1, _⟩ := hsupp _ h3
      simp [Fz, fz, a0z, a1z, oneFormEval, hf0, hα0, hα1]
    obtain ⟨u, hu, hadm, hu_out, htrans⟩ :=
      magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW hconv hesc
        hFz hFz_per hFz_supp hxray
    have hVu0 := vfV_eq_zero_of_nonpos_magCurv_escape hL hμz hlamz hKz hM hKLip hesc hu hadm
      hu_out ((hf.comp (hlinZ z)).of_le (by norm_num))
      ((hα₀.comp (hlinZ z)).of_le (by norm_num))
      ((hα₁.comp (hlinZ z)).of_le (by norm_num)) htrans
    exact ⟨u, hu, hadm, by rw [hVu0]; simp, htrans⟩
  have hX_ex : ∀ x : ℝ, x ∈ Set.Icc (-L / 2) (L / 2) →
      ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
        smNormSq L (μX x) (vfV u) ≤ (0 : ℝ) * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV u)) ∧
        ∀ p : R3, magVfX (μX x) (lamX x) u p =
          -(f (mk3 x (p 0) (p 1)) +
            oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
              (fun q => α₂ (mk3 x (q 0) (q 1))) p) := by
    intro x hx
    obtain ⟨hμx, hlamx, hKx, M, K, hM, hKLip, hW, hconv, hesc, hxray⟩ := hX x hx
    let fx : R2 → ℝ := fun q => f (mk3 x (q 0) (q 1))
    let a1x : R2 → ℝ := fun q => α₁ (mk3 x (q 0) (q 1))
    let a2x : R2 → ℝ := fun q => α₂ (mk3 x (q 0) (q 1))
    let Fx : R3 → ℝ := fun p => fx (xy2 p) + oneFormEval (μX x) a1x a2x p
    have hFx : ContDiff ℝ 3 Fx :=
      ((hf.comp (hlinX x)).comp (contDiff_xy2.of_le le_top)).add
        (oneFormEval_contDiff3 hμx (hα₁.comp (hlinX x)) (hα₂.comp (hlinX x)))
    have hFx_per : ∀ p : R3, Fx (p + mk3 0 0 (2 * Real.pi)) = Fx p := fun p => by
      dsimp only [Fx]
      have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
        ext j; fin_cases j <;> simp [xy2, mk2, mk3]
      rw [hxy, oneFormEval_periodic]
    have hFx_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → Fx p = 0 := fun p hp => by
      have h3 : ¬ (|mk3 x (p 0) (p 1) 0| < L / 2 ∧ |mk3 x (p 0) (p 1) 1| < L / 2 ∧
          |mk3 x (p 0) (p 1) 2| < L / 2) := fun ⟨_, h1, h2⟩ => hp ⟨h1, h2⟩
      obtain ⟨hf0, _, hα1, hα2⟩ := hsupp _ h3
      simp [Fx, fx, a1x, a2x, oneFormEval, hf0, hα1, hα2]
    obtain ⟨u, hu, hadm, hu_out, htrans⟩ :=
      magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW hconv hesc
        hFx hFx_per hFx_supp hxray
    have hVu0 := vfV_eq_zero_of_nonpos_magCurv_escape hL hμx hlamx hKx hM hKLip hesc hu hadm
      hu_out ((hf.comp (hlinX x)).of_le (by norm_num))
      ((hα₁.comp (hlinX x)).of_le (by norm_num))
      ((hα₂.comp (hlinX x)).of_le (by norm_num)) htrans
    exact ⟨u, hu, hadm, by rw [hVu0]; simp, htrans⟩
  classical
  let uZ : ℝ → R3 → ℝ := fun z =>
    if hz : z ∈ Set.Icc (-L / 2) (L / 2) then (hZ_ex z hz).choose else fun _ => 0
  let uX : ℝ → R3 → ℝ := fun x =>
    if hx : x ∈ Set.Icc (-L / 2) (L / 2) then (hX_ex x hx).choose else fun _ => 0
  have hZ_pack : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ 0) ∧
      ContDiff ℝ 3 (uZ z) ∧ IsPestovAdmissible L (uZ z) ∧
      smNormSq L (μZ z) (vfV (uZ z)) ≤
        (0 : ℝ) * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV (uZ z))) ∧
      ∀ p : R3, magVfX (μZ z) (lamZ z) (uZ z) p =
        -(f (mk3 (p 0) (p 1) z) +
          oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z))
            (fun q => α₁ (mk3 (q 0) (q 1) z)) p) := fun z hz => by
    have hsp := (hZ_ex z hz).choose_spec
    have huz : uZ z = (hZ_ex z hz).choose := dite_eq_left hz
    rw [huz]
    exact ⟨(hZ z hz).1, (hZ z hz).2.1, (hZ z hz).2.2.1, hsp⟩
  have hX_pack : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ 0) ∧
      ContDiff ℝ 3 (uX x) ∧ IsPestovAdmissible L (uX x) ∧
      smNormSq L (μX x) (vfV (uX x)) ≤
        (0 : ℝ) * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV (uX x))) ∧
      ∀ p : R3, magVfX (μX x) (lamX x) (uX x) p =
        -(f (mk3 x (p 0) (p 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
            (fun q => α₂ (mk3 x (q 0) (q 1))) p) := fun x hx => by
    have hsp := (hX_ex x hx).choose_spec
    have hux : uX x = (hX_ex x hx).choose := dite_eq_left hx
    rw [hux]
    exact ⟨(hX x hx).1, (hX x hx).2.1, (hX x hx).2.2.1, hsp⟩
  have h3d := magnetic_xray_solenoidal_injective_3D hL le_rfl le_rfl
    (by norm_num : (0 : ℝ) * 0 < 1) (hf.of_le (by norm_num)) (hα₀.of_le (by norm_num))
    (hα₁.of_le (by norm_num)) (hα₂.of_le (by norm_num)) hZ_pack hX_pack
  refine ⟨fun p => -uZ (p 2) (mk3 (p 0) (p 1) 0), ?_, h3d.2.1, h3d.2.2.1, h3d.2.2.2⟩
  intro x hx y hy z hz
  obtain ⟨hf0, _, hd0, hd1, hd2⟩ := h3d.1 x hx y hy z hz
  exact ⟨hf0, hd0, hd1, hd2⟩

end MagIntegralDataInjectivity

/-! ## Section 3: Curved Strictly Negative Magnetic Curvature Witness (`λ ≠ 0`, `K_mag < 0`) -/

section CurvedMagWitness

/-- Spatially varying, globally smooth, everywhere-nonzero (when `c ≠ 0`) magnetic intensity
`λ_c(x, y) = c / (1 + x² + y²)²`. -/
noncomputable def magDecayField (c : ℝ) (q : R2) : ℝ :=
  c / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2

lemma magDecayField_contDiff (c : ℝ) : ContDiff ℝ ⊤ (magDecayField c) := by
  have hpos : ∀ q : R2, (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 ≠ 0 := fun q =>
    pow_ne_zero 2 (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
  have hpoly : ContDiff ℝ ⊤ (fun q : R2 => (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) :=
    ((contDiff_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.pow 2)).pow 2
  exact contDiff_const.div hpoly hpos

lemma d2_magDecayField_0 (c : ℝ) (q : R2) :
    d2 0 (magDecayField c) q = -4 * c * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => magDecayField c (q + t • e2 0))
      (-4 * c * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) 0 := by
    have heq : (fun t : ℝ => magDecayField c (q + t • e2 0)) =
        fun t : ℝ => c / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) ^ 2 := by
      funext t; simp [magDecayField, e2]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const ((q 1) ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) ^ 2)
        (2 * (1 + (q 0) ^ 2 + (q 1) ^ 2) * (2 * q 0)) 0 := by
      refine (h1.pow 2).congr_deriv ?_
      simp only [add_zero]; ring
    have hdiv := (hasDerivAt_const (0 : ℝ) c).div h2
      (by simpa [add_zero] using pow_ne_zero 2 hpos.ne')
    refine hdiv.congr_deriv ?_
    simp only [add_zero]
    field_simp [hpos.ne']
    ring
  have h2 : HasDerivAt (fun t : ℝ => magDecayField c (q + t • e2 0))
      (d2 0 (magDecayField c) q) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd : HasFDerivAt (magDecayField c) (fderiv ℝ (magDecayField c) (q + (0 : ℝ) • e2 0))
        (q + (0 : ℝ) • e2 0) :=
      ((magDecayField_contDiff c).differentiable (by simp) _).hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 hline0
    simpa [Function.comp_def, d2] using hc
  exact h2.unique hline

lemma d2_magDecayField_1 (c : ℝ) (q : R2) :
    d2 1 (magDecayField c) q = -4 * c * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hline : HasDerivAt (fun t : ℝ => magDecayField c (q + t • e2 1))
      (-4 * c * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) 0 := by
    have heq : (fun t : ℝ => magDecayField c (q + t • e2 1)) =
        fun t : ℝ => c / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) ^ 2 := by
      funext t; simp [magDecayField, e2]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + (q 0) ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) ^ 2)
        (2 * (1 + (q 0) ^ 2 + (q 1) ^ 2) * (2 * q 1)) 0 := by
      refine (h1.pow 2).congr_deriv ?_
      simp only [add_zero]; ring
    have hdiv := (hasDerivAt_const (0 : ℝ) c).div h2
      (by simpa [add_zero] using pow_ne_zero 2 hpos.ne')
    refine hdiv.congr_deriv ?_
    simp only [add_zero]
    field_simp [hpos.ne']
    ring
  have h2 : HasDerivAt (fun t : ℝ => magDecayField c (q + t • e2 1))
      (d2 1 (magDecayField c) q) 0 := by
    have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hfd : HasFDerivAt (magDecayField c) (fderiv ℝ (magDecayField c) (q + (0 : ℝ) • e2 1))
        (q + (0 : ℝ) • e2 1) :=
      ((magDecayField_contDiff c).differentiable (by simp) _).hasFDerivAt
    have hc := hfd.comp_hasDerivAt 0 hline0
    simpa [Function.comp_def, d2] using hc
  exact h2.unique hline

/-- Exact Gaussian curvature formula `K(q) = -e^{-2μ_ε(q)} * 4ε / (1 + q₀² + q₁²)²`. -/
lemma gaussCurv2D_hypConfFactor_eq (ε : ℝ) (q : R2) :
    gaussCurv2D (hypConfFactor ε) q =
      -Real.exp (-2 * hypConfFactor ε q) * (4 * ε / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) := by
  have hpos : 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hd00 : d2 0 (d2 0 (hypConfFactor ε)) q =
      2 * ε * (1 - (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
    have heq : d2 0 (hypConfFactor ε) = fun z : R2 => 2 * ε * z 0 / (1 + (z 0) ^ 2 + (z 1) ^ 2) :=
      funext (d2_hypConfFactor_0 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0))
        (2 * ε * (1 - (q 0) ^ 2 + (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
      have hfn : (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0)) =
          fun t : ℝ => 2 * ε * (q 0 + t) / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
        funext t; rw [heq]; simp [e2]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 0 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul (2 * ε)
      have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
        simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const ((q 1) ^ 2)
      refine (hnum.div hden (by simpa using hpos.ne')).congr_deriv ?_
      simp only [add_zero]; ring
    have hcd : ContDiff ℝ 1 (d2 0 (hypConfFactor ε)) := by
      rw [heq]
      have hnum : ContDiff ℝ 1 (fun z : R2 => 2 * ε * z 0) :=
        contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top)
      have hden : ContDiff ℝ 1 (fun z : R2 => 1 + (z 0) ^ 2 + (z 1) ^ 2) :=
        (contDiff_const.add
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top).pow
            2)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top).pow
            2)
      exact hnum.div hden fun z => by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h2 : HasDerivAt (fun t : ℝ => d2 0 (hypConfFactor ε) (q + t • e2 0))
        (d2 0 (d2 0 (hypConfFactor ε)) q) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
      have hfd := (hcd.differentiable (by simp) (q + (0 : ℝ) • e2 0)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline0
    exact h2.unique hline
  have hd11 : d2 1 (d2 1 (hypConfFactor ε)) q =
      2 * ε * (1 + (q 0) ^ 2 - (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
    have heq : d2 1 (hypConfFactor ε) = fun z : R2 => 2 * ε * z 1 / (1 + (z 0) ^ 2 + (z 1) ^ 2) :=
      funext (d2_hypConfFactor_1 ε)
    have hline : HasDerivAt (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1))
        (2 * ε * (1 + (q 0) ^ 2 - (q 1) ^ 2) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) 0 := by
      have hfn : (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1)) =
          fun t : ℝ => 2 * ε * (q 1 + t) / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
        funext t; rw [heq]; simp [e2]
      rw [hfn]
      have hnum : HasDerivAt (fun t : ℝ => 2 * ε * (q 1 + t)) (2 * ε) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 1)).const_mul (2 * ε)
      have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
        have ha : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
        simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + (q 0) ^ 2)
      refine (hnum.div hden (by simpa using hpos.ne')).congr_deriv ?_
      simp only [add_zero]; ring
    have hcd : ContDiff ℝ 1 (d2 1 (hypConfFactor ε)) := by
      rw [heq]
      have hnum : ContDiff ℝ 1 (fun z : R2 => 2 * ε * z 1) :=
        contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top)
      have hden : ContDiff ℝ 1 (fun z : R2 => 1 + (z 0) ^ 2 + (z 1) ^ 2) :=
        (contDiff_const.add
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top).pow
            2)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.of_le le_top).pow
            2)
      exact hnum.div hden fun z => by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have h2 : HasDerivAt (fun t : ℝ => d2 1 (hypConfFactor ε) (q + t • e2 1))
        (d2 1 (d2 1 (hypConfFactor ε)) q) 0 := by
      have hline0 : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
      have hfd := (hcd.differentiable (by simp) (q + (0 : ℝ) • e2 1)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline0
    exact h2.unique hline
  unfold gaussCurv2D
  rw [hd00, hd11]
  ring

/-- **Strictly Negative Magnetic Curvature on `[-L/2, L/2]² × ℝ`** for `μ_ε` (`0 < ε ≤ 1/4`)
and nonzero spatially varying magnetic field `λ_c(x, y) = c / (1 + x² + y²)²` whenever
`|c| ≤ ε / Real.exp (ε * Real.log (1 + L ^ 2 / 2))`! -/
theorem magCurv2D_hypConfFactor_decay_neg {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    (hc : |c| ≤ ε / Real.exp (ε * Real.log (1 + L ^ 2 / 2))) :
    ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ θ : ℝ,
      magCurv2D (hypConfFactor ε) (magDecayField c) (mk3 x y θ) < 0 := by
  intro x hx y hy θ
  set q : R2 := mk2 x y
  set r2 : ℝ := 1 + x ^ 2 + y ^ 2
  have hr2_ge1 : 1 ≤ r2 := by dsimp only [r2]; nlinarith [sq_nonneg x, sq_nonneg y]
  have hr2_pos : 0 < r2 := by linarith
  have hxy : xy2 (mk3 x y θ) = q := by ext k; fin_cases k <;> rfl
  have h2mk : (mk3 x y θ) 2 = θ := rfl
  have hq0 : q 0 = x := rfl
  have hq1 : q 1 = y := rfl
  have hr2_le : r2 ≤ 1 + L ^ 2 / 2 := by
    have hx2 : x ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
    have hy2 : y ^ 2 ≤ (L / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (half_pos hL)]; exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
    dsimp only [r2]; nlinarith
  have hμ_ge0 : 0 ≤ hypConfFactor ε q :=
    mul_nonneg hε.le (Real.log_nonneg hr2_ge1)
  have hμ_le : hypConfFactor ε q ≤ ε * Real.log (1 + L ^ 2 / 2) := by
    unfold hypConfFactor
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hr2_pos hr2_le) hε.le
  set E_L : ℝ := Real.exp (ε * Real.log (1 + L ^ 2 / 2))
  have hEL_ge1 : 1 ≤ E_L := Real.one_le_exp (mul_nonneg hε.le (Real.log_nonneg (by nlinarith)))
  have hEL_pos : 0 < E_L := by linarith
  have heμ_le : Real.exp (hypConfFactor ε q) ≤ E_L := Real.exp_le_exp.mpr hμ_le
  -- Bound `e^{2μ} ≤ r2²` (since `2ε ≤ 1/2 ≤ 2` and `r2 ≥ 1`):
  have he2μ_le : Real.exp (2 * hypConfFactor ε q) ≤ r2 ^ 2 := by
    have hlog : 2 * hypConfFactor ε q ≤ Real.log (r2 ^ 2) := by
      rw [Real.log_pow]; unfold hypConfFactor
      have hln : 0 ≤ Real.log r2 := Real.log_nonneg hr2_ge1
      have : 2 * ε * Real.log r2 ≤ 2 * Real.log r2 := by nlinarith
      simpa [hq0, hq1, r2, mul_assoc] using this
    calc Real.exp (2 * hypConfFactor ε q)
        ≤ Real.exp (Real.log (r2 ^ 2)) := Real.exp_le_exp.mpr hlog
      _ = r2 ^ 2 := Real.exp_log (pow_pos hr2_pos 2)
  have hK : gaussCurv2D (hypConfFactor ε) q =
      -Real.exp (-2 * hypConfFactor ε q) * (4 * ε / r2 ^ 2) := by
    simpa [hq0, hq1, r2] using gaussCurv2D_hypConfFactor_eq ε q
  -- Compute `vfXperp (hypConfFactor ε) (fun z => magDecayField c (xy2 z)) (mk3 x y θ)`:
  have hd0_comp : dR 0 (fun z : R3 => magDecayField c (xy2 z)) (mk3 x y θ) =
      d2 0 (magDecayField c) q := by
    unfold dR d2
    have hfd := ((magDecayField_contDiff c).differentiable (by simp) q).hasFDerivAt
    have hxy_d : HasFDerivAt xy2 (fderiv ℝ xy2 (mk3 x y θ)) (mk3 x y θ) :=
      (contDiff_xy2.differentiable (by simp) _).hasFDerivAt
    have hc_fd := (hfd.comp (mk3 x y θ) hxy_d).fderiv
    have hfun : (fun z : R3 => magDecayField c (xy2 z)) = magDecayField c ∘ xy2 := rfl
    rw [hfun, hc_fd, ContinuousLinearMap.comp_apply]
    have hxy0 : fderiv ℝ xy2 (mk3 x y θ) (b3 0) = e2 0 := by
      have hlin : HasDerivAt (fun t : ℝ => xy2 (mk3 x y θ + t • b3 0)) (e2 0) 0 := by
        have heq : (fun t : ℝ => xy2 (mk3 x y θ + t • b3 0)) = fun t => q + t • e2 0 := by
          funext t; ext j; fin_cases j <;> simp [xy2, mk2, mk3, b3, e2, q]
        rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
      have hlin2 : HasDerivAt (fun t : ℝ => mk3 x y θ + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add (mk3 x y θ)
      have hxy_d0 : HasFDerivAt xy2 (fderiv ℝ xy2 (mk3 x y θ + (0 : ℝ) • b3 0))
          (mk3 x y θ + (0 : ℝ) • b3 0) := (contDiff_xy2.differentiable (by simp) _).hasFDerivAt
      have hc0 : HasDerivAt (fun t : ℝ => xy2 (mk3 x y θ + t • b3 0))
          (fderiv ℝ xy2 (mk3 x y θ) (b3 0)) 0 := by
        simpa [Function.comp_def] using hxy_d0.comp_hasDerivAt 0 hlin2
      exact hc0.unique hlin
    rw [hxy0]
  have hd1_comp : dR 1 (fun z : R3 => magDecayField c (xy2 z)) (mk3 x y θ) =
      d2 1 (magDecayField c) q := by
    unfold dR d2
    have hfd := ((magDecayField_contDiff c).differentiable (by simp) q).hasFDerivAt
    have hxy_d : HasFDerivAt xy2 (fderiv ℝ xy2 (mk3 x y θ)) (mk3 x y θ) :=
      (contDiff_xy2.differentiable (by simp) _).hasFDerivAt
    have hc_fd := (hfd.comp (mk3 x y θ) hxy_d).fderiv
    have hfun : (fun z : R3 => magDecayField c (xy2 z)) = magDecayField c ∘ xy2 := rfl
    rw [hfun, hc_fd, ContinuousLinearMap.comp_apply]
    have hxy1 : fderiv ℝ xy2 (mk3 x y θ) (b3 1) = e2 1 := by
      have hlin : HasDerivAt (fun t : ℝ => xy2 (mk3 x y θ + t • b3 1)) (e2 1) 0 := by
        have heq : (fun t : ℝ => xy2 (mk3 x y θ + t • b3 1)) = fun t => q + t • e2 1 := by
          funext t; ext j; fin_cases j <;> simp [xy2, mk2, mk3, b3, e2, q]
        rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
      have hlin2 : HasDerivAt (fun t : ℝ => mk3 x y θ + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add (mk3 x y θ)
      have hxy_d1 : HasFDerivAt xy2 (fderiv ℝ xy2 (mk3 x y θ + (0 : ℝ) • b3 1))
          (mk3 x y θ + (0 : ℝ) • b3 1) := (contDiff_xy2.differentiable (by simp) _).hasFDerivAt
      have hc1 : HasDerivAt (fun t : ℝ => xy2 (mk3 x y θ + t • b3 1))
          (fderiv ℝ xy2 (mk3 x y θ) (b3 1)) 0 := by
        simpa [Function.comp_def] using hxy_d1.comp_hasDerivAt 0 hlin2
      exact hc1.unique hlin
    rw [hxy1]
  have hd2_comp : dR 2 (fun z : R3 => magDecayField c (xy2 z)) (mk3 x y θ) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => mk3 x y θ + t • b3 2) (b3 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add (mk3 x y θ)
    have hfd := (((magDecayField_contDiff c).comp (contDiff_xy2.of_le le_top)).differentiable
      (by simp) (mk3 x y θ + (0 : ℝ) • b3 2)).hasFDerivAt
    have h1 := hfd.comp_hasDerivAt 0 hline
    have hconst : ((magDecayField c ∘ xy2) ∘ fun t : ℝ => mk3 x y θ + t • b3 2) =
        fun _ => magDecayField c q := funext fun t => by
      dsimp only [Function.comp_apply]
      congr 1; ext j; fin_cases j <;> simp [xy2, mk2, mk3, b3, q]
    rw [hconst] at h1
    have hres : fderiv ℝ (magDecayField c ∘ xy2) (mk3 x y θ) (b3 2) = 0 := by
      simpa using h1.unique (hasDerivAt_const (0 : ℝ) (magDecayField c q))
    exact hres
  -- Bound `|vfXperp (hypConfFactor ε) λ_c| ≤ e^{-2μ} * E_L * 2|c| / r2²`:
  have hXp_abs : |vfXperp (hypConfFactor ε) (fun z => magDecayField c (xy2 z)) (mk3 x y θ)| ≤
      Real.exp (-2 * hypConfFactor ε q) * (2 * |c| * E_L / r2 ^ 2) := by
    unfold vfXperp
    rw [hxy, h2mk, hd0_comp, hd1_comp, hd2_comp, d2_magDecayField_0, d2_magDecayField_1]
    have hsub0 : (-Real.sin θ * (-4 * c * q 0 / (1 + q 0 ^ 2 + q 1 ^ 2) ^ 3) +
        Real.cos θ * (-4 * c * q 1 / (1 + q 0 ^ 2 + q 1 ^ 2) ^ 3) -
        (d2 0 (hypConfFactor ε) q * Real.cos θ + d2 1 (hypConfFactor ε) q * Real.sin θ) * 0) =
        4 * c * (x * Real.sin θ - y * Real.cos θ) / r2 ^ 3 := by
      simp only [hq0, hq1, r2]; ring
    rw [hsub0, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (pow_pos hr2_pos 3)]
    have hcs_xy : |x * Real.sin θ - y * Real.cos θ| ≤ r2 / 2 := by
      have hsq : (x * Real.sin θ - y * Real.cos θ) ^ 2 ≤ x ^ 2 + y ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (x * Real.cos θ + y * Real.sin θ)]
      have hlin : x ^ 2 + y ^ 2 ≤ (r2 / 2) ^ 2 := by
        dsimp only [r2]; nlinarith [sq_nonneg (x ^ 2 + y ^ 2 - 1)]
      exact abs_le_of_sq_le_sq (hsq.trans hlin) (by linarith)
    have hexp_split : Real.exp (-hypConfFactor ε q) =
        Real.exp (-2 * hypConfFactor ε q) * Real.exp (hypConfFactor ε q) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have h1 : 4 * |c| * |x * Real.sin θ - y * Real.cos θ| / r2 ^ 3 ≤ 2 * |c| / r2 ^ 2 := by
      have hnum : 4 * |c| * |x * Real.sin θ - y * Real.cos θ| ≤ 2 * |c| * r2 := by
        calc 4 * |c| * |x * Real.sin θ - y * Real.cos θ|
            ≤ 4 * |c| * (r2 / 2) := mul_le_mul_of_nonneg_left hcs_xy (by positivity)
          _ = 2 * |c| * r2 := by ring
      calc 4 * |c| * |x * Real.sin θ - y * Real.cos θ| / r2 ^ 3
          ≤ (2 * |c| * r2) / r2 ^ 3 := div_le_div_of_nonneg_right hnum (pow_nonneg hr2_pos.le 3)
        _ = 2 * |c| / r2 ^ 2 := by field_simp [hr2_pos.ne']
    have h2 : Real.exp (hypConfFactor ε q) *
        (4 * |c| * |x * Real.sin θ - y * Real.cos θ| / r2 ^ 3) ≤
        E_L * (2 * |c| / r2 ^ 2) :=
      mul_le_mul heμ_le h1 (by positivity) hEL_pos.le
    calc Real.exp (-2 * hypConfFactor ε q) * Real.exp (hypConfFactor ε q) *
          (4 * |c| * |x * Real.sin θ - y * Real.cos θ| / r2 ^ 3)
        = Real.exp (-2 * hypConfFactor ε q) *
            (Real.exp (hypConfFactor ε q) *
              (4 * |c| * |x * Real.sin θ - y * Real.cos θ| / r2 ^ 3)) := by ring
      _ ≤ Real.exp (-2 * hypConfFactor ε q) * (E_L * (2 * |c| / r2 ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-2 * hypConfFactor ε q) * (2 * |c| * E_L / r2 ^ 2) := by ring
  -- Bound `λ_c(q)² ≤ e^{-2μ} * c² / r2²`:
  have hlam2 : (magDecayField c q) ^ 2 ≤ Real.exp (-2 * hypConfFactor ε q) * (c ^ 2 / r2 ^ 2) := by
    have hinv : 1 / r2 ^ 2 ≤ Real.exp (-2 * hypConfFactor ε q) := by
      rw [show (-2 : ℝ) * hypConfFactor ε q = -(2 * hypConfFactor ε q) by ring, Real.exp_neg,
        ← one_div]
      exact (one_div_le_one_div (pow_pos hr2_pos 2) (Real.exp_pos _)).mpr he2μ_le
    have heq : (magDecayField c q) ^ 2 = (1 / r2 ^ 2) * (c ^ 2 / r2 ^ 2) := by
      unfold magDecayField; simp only [hq0, hq1, r2]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hcEL : |c| * E_L ≤ ε := (le_div_iff₀ hEL_pos).mp hc
  have hc_le_eps : |c| ≤ ε := by
    calc |c| = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * E_L := mul_le_mul_of_nonneg_left hEL_ge1 (abs_nonneg c)
      _ ≤ ε := hcEL
  have hc2_le : c ^ 2 ≤ ε := by
    calc c ^ 2 = |c| * |c| := by rw [← sq_abs, sq]
      _ ≤ ε * 1 := mul_le_mul hc_le_eps (hc_le_eps.trans (by linarith)) (abs_nonneg c) hε.le
      _ = ε := mul_one _
  have hcoeff : 2 * |c| * E_L + c ^ 2 < 4 * ε := by linarith
  have hfac_pos : 0 < Real.exp (-2 * hypConfFactor ε q) / r2 ^ 2 := by positivity
  unfold magCurv2D
  rw [hxy, hK]
  have hXp_ge : -Real.exp (-2 * hypConfFactor ε q) * (2 * |c| * E_L / r2 ^ 2) ≤
      vfXperp (hypConfFactor ε) (fun z => magDecayField c (xy2 z)) (mk3 x y θ) := by
    have := (abs_le.mp hXp_abs).1; linarith
  calc -Real.exp (-2 * hypConfFactor ε q) * (4 * ε / r2 ^ 2) -
        vfXperp (hypConfFactor ε) (fun z => magDecayField c (xy2 z)) (mk3 x y θ) +
        magDecayField c q ^ 2
      ≤ -Real.exp (-2 * hypConfFactor ε q) * (4 * ε / r2 ^ 2) -
          (-Real.exp (-2 * hypConfFactor ε q) * (2 * |c| * E_L / r2 ^ 2)) +
          Real.exp (-2 * hypConfFactor ε q) * (c ^ 2 / r2 ^ 2) := by linarith
    _ = (Real.exp (-2 * hypConfFactor ε q) / r2 ^ 2) * (2 * |c| * E_L + c ^ 2 - 4 * ε) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hfac_pos (by linarith)

end CurvedMagWitness

/-! ## Section 3b: Magnetic Convexity, Uniform Escape, `IsBoundedContDiff 3` & Capstone -/

section CurvedMagFlowWitness

private lemma isBoundedContDiff_step_R3 {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hC₀ : ∃ C, ∀ p, ‖f p‖ ≤ C) (hdj : ∀ j : Fin 3, IsBoundedContDiff n (dR j f)) :
    IsBoundedContDiff (n + 1) f := by
  obtain ⟨C₀, hC₀⟩ := hC₀
  refine ⟨hf.of_le le_top, fun k hk => ?_⟩
  cases k with
  | zero =>
    refine ⟨C₀, fun p => ?_⟩
    simpa [norm_iteratedFDeriv_zero] using hC₀ p
  | succ k' =>
    have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
    let L : Fin 3 → ℝ →L[ℝ] (R3 →L[ℝ] ℝ) := fun j =>
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ)
    have hfd_L : fderiv ℝ f = fun p => ∑ j : Fin 3, L j (dR j f p) := by
      funext p; ext v
      simp only [FunLike.coe_sum, Finset.sum_apply, L, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
      have hv : v = ∑ j : Fin 3, v j • b3 j := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_three, b3]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hC : ∀ j : Fin 3, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k' (dR j f) p‖ ≤ C := fun j =>
      (hdj j).2 k' hk'
    choose Cj hCj using hC
    refine ⟨∑ j : Fin 3, ‖L j‖ * max (Cj j) 0, fun p => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
      hfd_L]
    have hsum_cd : ∀ j : Fin 3, ContDiffAt ℝ k' (fun q => L j (dR j f q)) p := fun j =>
      ((L j).contDiff.comp ((hdj j).1.of_le (by exact_mod_cast hk'))).contDiffAt
    have h0 : ContDiffAt ℝ k' (fun q => L 0 (dR 0 f q)) p := hsum_cd 0
    have h1 : ContDiffAt ℝ k' (fun q => L 1 (dR 1 f q)) p := hsum_cd 1
    have h2 : ContDiffAt ℝ k' (fun q => L 2 (dR 2 f q)) p := hsum_cd 2
    have h01 : ContDiffAt ℝ k' ((fun q => L 0 (dR 0 f q)) + (fun q => L 1 (dR 1 f q))) p :=
      h0.add h1
    have hfun : (fun q => ∑ j : Fin 3, L j (dR j f q)) =
        ((fun q => L 0 (dR 0 f q)) + (fun q => L 1 (dR 1 f q))) + (fun q => L 2 (dR 2 f q)) := by
      funext q; simp [Fin.sum_univ_three]
    have hiter_sum : iteratedFDeriv ℝ k' (fun q => ∑ j : Fin 3, L j (dR j f q)) p =
        ∑ j : Fin 3, iteratedFDeriv ℝ k' (fun q => L j (dR j f q)) p := by
      rw [hfun, Fin.sum_univ_three, iteratedFDeriv_add_apply h01 h2, iteratedFDeriv_add_apply h0 h1]
    rw [hiter_sum]
    have htri : ‖∑ j : Fin 3, iteratedFDeriv ℝ k' (fun q => L j (dR j f q)) p‖ ≤
        ∑ j : Fin 3, ‖iteratedFDeriv ℝ k' (fun q => L j (dR j f q)) p‖ := norm_sum_le _ _
    refine htri.trans (Finset.sum_le_sum fun j _ => ?_)
    exact ((L j).norm_iteratedFDeriv_comp_left
      (((hdj j).1.of_le (by exact_mod_cast hk')).contDiffAt (x := p)) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((hCj j p).trans (le_max_left _ _)) (norm_nonneg _))

private lemma isBoundedContDiff_zero_R3 (n : ℕ) :
    IsBoundedContDiff n (fun _ : R3 => (0 : ℝ)) := by
  refine ⟨contDiff_const, fun k _ => ⟨0, fun p => ?_⟩⟩
  cases k with
  | zero => simp
  | succ k' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]

private lemma isBoundedContDiff_add_R3 {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p + g p) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun p => ?_⟩
  rw [show (fun q => f q + g q) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf p) (hCg p))

private lemma isBoundedContDiff_cmul_R3 {n : ℕ} (c : ℝ) {f : R3 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun p => c * f p) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * max Cf 0, fun p => ?_⟩
  rw [show (fun q => c * f q) = c • f from rfl, iteratedFDeriv_const_smul_apply
    (hf.1.of_le (by exact_mod_cast hk)).contDiffAt, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hCf p).trans (le_max_left _ _)) (abs_nonneg c)

private lemma isBoundedContDiff_mul_R3 {n : ℕ} {f g : R3 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun p => f p * g p) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  have hCi : ∀ i : Fin (k + 1), ∃ Cf Cg, (∀ p, ‖iteratedFDeriv ℝ i f p‖ ≤ Cf) ∧
      (∀ p, ‖iteratedFDeriv ℝ (k - i) g p‖ ≤ Cg) := fun i => by
    obtain ⟨Cf, hCf⟩ := hf.2 i (by omega)
    obtain ⟨Cg, hCg⟩ := hg.2 (k - i) (by omega)
    exact ⟨max Cf 0, max Cg 0, fun p => (hCf p).trans (le_max_left _ _),
      fun p => (hCg p).trans (le_max_left _ _)⟩
  choose Cf Cg hCf hCg using hCi
  refine ⟨∑ i : Fin (k + 1), (k.choose i : ℝ) * (Cf i * Cg i), fun p => ?_⟩
  have hle := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear
    hf.1 hg.1 p (by exact_mod_cast hk)
  have hmul_op : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    simp [Real.norm_eq_abs, one_mul]
  calc ‖iteratedFDeriv ℝ k (fun q => f q * g q) p‖
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (k - i) g p‖ := hle
    _ ≤ 1 * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (k - i) g p‖ :=
          mul_le_mul_of_nonneg_right hmul_op (Finset.sum_nonneg fun _ _ => by positivity)
    _ = ∑ i : Fin (k + 1), (k.choose i : ℝ) *
            (‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (k - i) g p‖) := by
          rw [one_mul, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i : Fin (k + 1), (k.choose i : ℝ) * (Cf i * Cg i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (mul_le_mul (hCf i p) (hCg i p) (norm_nonneg _)
              ((norm_nonneg _).trans (hCf i p))) (Nat.cast_nonneg _)

private lemma magDecay_isBoundedContDiff_R3_u :
    IsBoundedContDiff 3 (fun p : R3 => (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹) := by
  let u : R3 → ℝ := fun p => (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹
  let v₀ : R3 → ℝ := fun p => p 0 * u p
  let v₁ : R3 → ℝ := fun p => p 1 * u p
  have hpos : ∀ p : R3, 0 < 1 + (p 0) ^ 2 + (p 1) ^ 2 := fun p => by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp0 : ContDiff ℝ ⊤ (fun p : R3 => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun p : R3 => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  have hu_cd : ContDiff ℝ ⊤ u :=
    ((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).inv fun p => (hpos p).ne'
  have hv0_cd : ContDiff ℝ ⊤ v₀ := hp0.mul hu_cd
  have hv1_cd : ContDiff ℝ ⊤ v₁ := hp1.mul hu_cd
  have hu_bd : ∀ p : R3, ‖u p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos p))]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
  have hv0_bd : ∀ p : R3, ‖v₀ p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs]
    have h1 : |p 0| ≤ 1 + (p 0) ^ 2 + (p 1) ^ 2 := by
      have : |p 0| ≤ 1 + (p 0) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 0 - 1), sq_nonneg (p 0 + 1)]
      nlinarith [sq_nonneg (p 1)]
    calc |p 0 * u p| = |p 0| * (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹ := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p))]
      _ ≤ (1 + (p 0) ^ 2 + (p 1) ^ 2) * (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (hpos p)).le
      _ = 1 := mul_inv_cancel₀ (hpos p).ne'
  have hv1_bd : ∀ p : R3, ‖v₁ p‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs]
    have h1 : |p 1| ≤ 1 + (p 0) ^ 2 + (p 1) ^ 2 := by
      have : |p 1| ≤ 1 + (p 1) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]
      nlinarith [sq_nonneg (p 0)]
    calc |p 1 * u p| = |p 1| * (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹ := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr (hpos p))]
      _ ≤ (1 + (p 0) ^ 2 + (p 1) ^ 2) * (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (hpos p)).le
      _ = 1 := mul_inv_cancel₀ (hpos p).ne'
  -- Exact partial derivatives of `{u, v₀, v₁}`:
  have hd_line : ∀ {f : R3 → ℝ}, ContDiff ℝ ⊤ f → ∀ (j : Fin 3) (g : R3 → ℝ),
      (∀ p, HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (g p) 0) → dR j f = g := by
    intro f hf j g hg
    funext p
    have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add p
    have hfd := (hf.differentiable (by simp) (p + (0 : ℝ) • b3 j)).hasFDerivAt
    have h1 := hfd.comp_hasDerivAt 0 hline0
    have h2 : HasDerivAt (fun t : ℝ => f (p + t • b3 j)) (dR j f p) 0 := by
      simpa [Function.comp_def, dR] using h1
    exact h2.unique (hg p)
  have hdu0 : dR 0 u = fun p => (-2 : ℝ) * (v₀ p * u p) := hd_line hu_cd 0 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 0)) = fun t => (1 + (p 0 + t) ^ 2 + p 1 ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (p 0 + t) ^ 2 + p 1 ^ 2) (2 * p 0) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      simpa [add_zero, pow_one, mul_one] using ((ha.pow 2).const_add 1).add_const (p 1 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₀, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu1 : dR 1 u = fun p => (-2 : ℝ) * (v₁ p * u p) := hd_line hu_cd 1 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 1)) = fun t => (1 + p 0 ^ 2 + (p 1 + t) ^ 2)⁻¹ := by
      funext t; simp [u, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => 1 + p 0 ^ 2 + (p 1 + t) ^ 2) (2 * p 1) 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
      simpa [add_zero, pow_one, mul_one] using (ha.pow 2).const_add (1 + p 0 ^ 2)
    refine (h1.inv (by simpa using (hpos p).ne')).congr_deriv ?_
    dsimp only [v₁, u]; simp only [add_zero]; field_simp [(hpos p).ne']
  have hdu2 : dR 2 u = fun _ => 0 := hd_line hu_cd 2 _ fun p => by
    have heq : (fun t : ℝ => u (p + t • b3 2)) = fun _ => u p := by
      funext t; simp [u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv0_0 : dR 0 v₀ = fun p => u p + (-2 : ℝ) * (v₀ p * v₀ p) := hd_line hv0_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 0)) = fun t => (p 0 + t) * u (p + t • b3 0) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd := (hu_cd.differentiable (by simp) (p + (0 : ℝ) • b3 0)).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₀]; ring
  have hdv0_1 : dR 1 v₀ = fun p => (-2 : ℝ) * (v₀ p * v₁ p) := hd_line hv0_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 1)) = fun t => p 0 * u (p + t • b3 1) := by
      funext t; simp [v₀, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd := (hu_cd.differentiable (by simp) (p + (0 : ℝ) • b3 1)).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h2.const_mul (p 0)).congr_deriv ?_; dsimp only [v₀]; ring
  have hdv0_2 : dR 2 v₀ = fun _ => 0 := hd_line hv0_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₀ (p + t • b3 2)) = fun _ => v₀ p := by
      funext t; simp [v₀, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hdv1_0 : dR 0 v₁ = fun p => (-2 : ℝ) * (v₀ p * v₁ p) := hd_line hv1_cd 0 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 0)) = fun t => p 1 * u (p + t • b3 0) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 0)) ((-2 : ℝ) * (v₀ p * u p)) 0 := by
      rw [← congrFun hdu0 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 0) (b3 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0)).const_add p
      have hfd := (hu_cd.differentiable (by simp) (p + (0 : ℝ) • b3 0)).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h2.const_mul (p 1)).congr_deriv ?_; dsimp only [v₁]; ring
  have hdv1_1 : dR 1 v₁ = fun p => u p + (-2 : ℝ) * (v₁ p * v₁ p) := hd_line hv1_cd 1 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 1)) = fun t => (p 1 + t) * u (p + t • b3 1) := by
      funext t; simp [v₁, b3]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 : HasDerivAt (fun t : ℝ => u (p + t • b3 1)) ((-2 : ℝ) * (v₁ p * u p)) 0 := by
      rw [← congrFun hdu1 p]
      have hline0 : HasDerivAt (fun t : ℝ => p + t • b3 1) (b3 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 1)).const_add p
      have hfd := (hu_cd.differentiable (by simp) (p + (0 : ℝ) • b3 1)).hasFDerivAt
      simpa [Function.comp_def, dR] using hfd.comp_hasDerivAt 0 hline0
    refine (h1.mul h2).congr_deriv ?_
    simp only [zero_smul, add_zero, one_mul]; dsimp only [v₁]; ring
  have hdv1_2 : dR 2 v₁ = fun _ => 0 := hd_line hv1_cd 2 _ fun p => by
    have heq : (fun t : ℝ => v₁ (p + t • b3 2)) = fun _ => v₁ p := by
      funext t; simp [v₁, u, b3]
    rw [heq]; exact hasDerivAt_const 0 _
  have hall : ∀ n : ℕ, IsBoundedContDiff n u ∧ IsBoundedContDiff n v₀ ∧ IsBoundedContDiff n v₁ := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨hu_cd.of_le le_top, fun k hk => ?_⟩, ⟨hv0_cd.of_le le_top, fun k hk => ?_⟩,
        ⟨hv1_cd.of_le le_top, fun k hk => ?_⟩⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact ⟨1, fun p => by simpa [norm_iteratedFDeriv_zero] using hu_bd p⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact ⟨1, fun p => by simpa [norm_iteratedFDeriv_zero] using hv0_bd p⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact ⟨1, fun p => by simpa [norm_iteratedFDeriv_zero] using hv1_bd p⟩
    | succ n ih =>
      obtain ⟨ihu, ihv0, ihv1⟩ := ih
      refine ⟨isBoundedContDiff_step_R3 hu_cd ⟨1, hu_bd⟩ fun j => ?_,
        isBoundedContDiff_step_R3 hv0_cd ⟨1, hv0_bd⟩ fun j => ?_,
        isBoundedContDiff_step_R3 hv1_cd ⟨1, hv1_bd⟩ fun j => ?_⟩
      · fin_cases j
        · change IsBoundedContDiff n (dR 0 u); rw [hdu0]
          exact isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv0 ihu)
        · change IsBoundedContDiff n (dR 1 u); rw [hdu1]
          exact isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv1 ihu)
        · change IsBoundedContDiff n (dR 2 u); rw [hdu2]; exact isBoundedContDiff_zero_R3 n
      · fin_cases j
        · change IsBoundedContDiff n (dR 0 v₀); rw [hdv0_0]
          exact isBoundedContDiff_add_R3 ihu
            (isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv0 ihv0))
        · change IsBoundedContDiff n (dR 1 v₀); rw [hdv0_1]
          exact isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv0 ihv1)
        · change IsBoundedContDiff n (dR 2 v₀); rw [hdv0_2]; exact isBoundedContDiff_zero_R3 n
      · fin_cases j
        · change IsBoundedContDiff n (dR 0 v₁); rw [hdv1_0]
          exact isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv0 ihv1)
        · change IsBoundedContDiff n (dR 1 v₁); rw [hdv1_1]
          exact isBoundedContDiff_add_R3 ihu
            (isBoundedContDiff_cmul_R3 (-2) (isBoundedContDiff_mul_R3 ihv1 ihv1))
        · change IsBoundedContDiff n (dR 2 v₁); rw [hdv1_2]; exact isBoundedContDiff_zero_R3 n
  exact (hall 3).1

private lemma magDecay_isBoundedContDiff_vec (c : ℝ) :
    IsBoundedContDiff 3 (fun p : R3 => mk3 0 0 (magDecayField c (xy2 p))) := by
  have hu := magDecay_isBoundedContDiff_R3_u
  have hlam : IsBoundedContDiff 3 (fun p : R3 => magDecayField c (xy2 p)) := by
    have heq : (fun p : R3 => magDecayField c (xy2 p)) =
        fun p => c * ((1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹ * (1 + (p 0) ^ 2 + (p 1) ^ 2)⁻¹) := by
      funext p; unfold magDecayField
      simp only [xy2_apply_0', xy2_apply_1', div_eq_mul_inv, sq, mul_inv_rev]
    rw [heq]
    exact isBoundedContDiff_cmul_R3 c (isBoundedContDiff_mul_R3 hu hu)
  let L : ℝ →L[ℝ] R3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b3 2)
  have hsplit : (fun p : R3 => mk3 0 0 (magDecayField c (xy2 p))) =
      L ∘ (fun p : R3 => magDecayField c (xy2 p)) := by
    funext p; ext i; fin_cases i <;> simp [L, mk3, b3, ContinuousLinearMap.smulRight_apply]
  rw [hsplit]
  refine ⟨L.contDiff.comp hlam.1, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hlam.2 k hk
  refine ⟨‖L‖ * max C 0, fun p => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hlam.1.contDiffAt (x := p))
    (by exact_mod_cast hk)).trans
    (mul_le_mul_of_nonneg_left ((hC p).trans (le_max_left _ _)) (norm_nonneg _))

end CurvedMagFlowWitness

/-! ## Section 3c: Magnetic Convexity, Uniform Escape & Non-Vacuous Curved Witness Capstone -/

section CurvedMagConvexEscape

private lemma hyp_exp_le_one_add_r2 {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (q : R2) :
    Real.exp (hypConfFactor ε q) ≤ 1 + (q 0) ^ 2 + (q 1) ^ 2 := by
  set r2 : ℝ := 1 + (q 0) ^ 2 + (q 1) ^ 2
  have hr2_ge1 : 1 ≤ r2 := by dsimp only [r2]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
  have hr2_pos : 0 < r2 := by linarith
  have hlog : hypConfFactor ε q ≤ Real.log r2 := by
    unfold hypConfFactor
    have hln : 0 ≤ Real.log r2 := Real.log_nonneg hr2_ge1
    nlinarith
  calc Real.exp (hypConfFactor ε q) ≤ Real.exp (Real.log r2) := Real.exp_le_exp.mpr hlog
    _ = r2 := Real.exp_log hr2_pos

/-- **Global Strict Magnetic Convexity of `(-a, a)²` for `hypConfFactor ε` + `magDecayField c`:**
holds for ALL `0 < ε ≤ 1/4` and ALL `|c| < 2 ε a`! -/
theorem magDecay_convex_square {ε a c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (_ha : 0 < a) (hc : |c| < 2 * ε * a)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor ε) (magDecayField c) p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField (hypConfFactor ε) (magDecayField c))) :
    IsMagConvexSquare a hM hKLip := by
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  let γ : ℝ → R3 := fun s => magGeodesicFlow2D hM hKLip s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hxd : ∀ s, HasDerivAt x (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hKLip p s)
      simpa [Function.comp_def, x, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hKLip p s)
      simpa [Function.comp_def, y, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s)) +
      magDecayField c (xy2 (γ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      s (odeGlobalFlow_hasDerivAt hM hKLip p s)
    simpa [Function.comp_def, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
        (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hxdd_crit : ∀ s, Real.cos (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.cos (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          (d2 0 (hypConfFactor ε) (xy2 (γ s)) -
            Real.exp (hypConfFactor ε (xy2 (γ s))) * magDecayField c (xy2 (γ s)) *
              Real.sin (θ s))) s := by
    intro s hcos0
    have hsin2 : Real.sin (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hcos0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hcos0]
    have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.exp (-hypConfFactor ε (xy2 (γ s))) =
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
        Real.exp (hypConfFactor ε (xy2 (γ s))) = Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 0 (hypConfFactor ε) (xy2 (γ s))) * hsin2 +
      (magDecayField c (xy2 (γ s)) * Real.sin (θ s)) * hexp1
  have hydd_crit : ∀ s, Real.sin (θ s) = 0 →
      HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.sin (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          (d2 1 (hypConfFactor ε) (xy2 (γ s)) +
            Real.exp (hypConfFactor ε (xy2 (γ s))) * magDecayField c (xy2 (γ s)) *
              Real.cos (θ s))) s := by
    intro s hsin0
    have hcos2 : Real.cos (θ s) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (θ s); rw [hsin0] at this; linarith
    have hd1 := ((hμd s).neg.exp).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))
    refine hd1.congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply]
    rw [hsin0]
    have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.exp (-hypConfFactor ε (xy2 (γ s))) =
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
        Real.exp (hypConfFactor ε (xy2 (γ s))) = Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) ^ 2) * hexp2 +
      (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 1 (hypConfFactor ε) (xy2 (γ s))) * hcos2 -
      (magDecayField c (xy2 (γ s)) * Real.cos (θ s)) * hexp1
  -- Maximum principle on `[t₁, t₂]`: at an extreme with `|f s₀| ≥ a`, `f'(s₀) = 0` forces a
  -- strict sign on `f''(s₀)`, contradicting local extremality!
  have hmax_princ : ∀ (f f' : ℝ → ℝ),
      (∀ s, HasDerivAt f (f' s) s) →
      (∀ s, f' s = 0 → (a ≤ f s → ∃ d > 0, HasDerivAt f' d s) ∧
        (f s ≤ -a → ∃ d < 0, HasDerivAt f' d s)) →
      |f t₁| < a → |f t₂| < a → |f t| < a := by
    intro f f' hfd hcrit hf1 hf2
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hfd s).continuousAt
    rw [abs_lt]
    constructor
    · obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMinOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hmin_le : f s₀ ≤ f t := hs₀_min ⟨ht1, ht2⟩
      by_contra hle; push Not at hle
      have hfs₀_le : f s₀ ≤ -a := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).1]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).1]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_min : IsLocalMin f s₀ :=
        hs₀_min.isLocalMin (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_min.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_neg, hdd⟩ := (hcrit s₀ hderiv0).2 hfs₀_le
      have hev_neg : ∀ᶠ s in 𝓝[>] s₀, f' s < 0 := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hlt := (tendsto_order.mp htend).2 0 hd_neg
        filter_upwards [hlt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_neg_iff.mp hs_sl).resolve_left (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
      obtain ⟨r, hr, hr_min⟩ := Metric.mem_nhds_iff.mp hloc_min
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hanti : StrictAntiOn f (Icc s₀ (s₀ + h)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hlt_min : f (s₀ + h) < f s₀ :=
        hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hge_min : f s₀ ≤ f (s₀ + h) := hr_min (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
    · obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := (isCompact_Icc (a := t₁) (b := t₂)).exists_isMaxOn
        ⟨t, ht1, ht2⟩ hfc.continuousOn
      have hle_max : f t ≤ f s₀ := hs₀_max ⟨ht1, ht2⟩
      by_contra hge; push Not at hge
      have hfs₀_ge : a ≤ f s₀ := by linarith
      have hs₀_ne1 : s₀ ≠ t₁ := fun h => by subst h; linarith [(abs_lt.mp hf1).2]
      have hs₀_ne2 : s₀ ≠ t₂ := fun h => by subst h; linarith [(abs_lt.mp hf2).2]
      have hs₀_int : s₀ ∈ Ioo t₁ t₂ :=
        ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne1), lt_of_le_of_ne hs₀_mem.2 hs₀_ne2⟩
      have hloc_max : IsLocalMax f s₀ :=
        hs₀_max.isLocalMax (Icc_mem_nhds hs₀_int.1 hs₀_int.2)
      have hderiv0 : f' s₀ = 0 := hloc_max.hasDerivAt_eq_zero (hfd s₀)
      obtain ⟨d, hd_pos, hdd⟩ := (hcrit s₀ hderiv0).1 hfs₀_ge
      have hev_pos : ∀ᶠ s in 𝓝[>] s₀, 0 < f' s := by
        have htend := hasDerivAt_iff_tendsto_slope.mp hdd
        have hgt := (tendsto_order.mp htend).1 0 hd_pos
        filter_upwards [hgt.filter_mono (nhdsWithin_mono s₀ fun s hs => ne_of_gt hs),
          self_mem_nhdsWithin] with s hs_sl hs_gt
        have hsub : 0 < s - s₀ := sub_pos.mpr hs_gt
        simp only [slope_def_field, hderiv0, sub_zero] at hs_sl
        exact (div_pos_iff.mp hs_sl).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
      obtain ⟨δ', hδ', hδ'_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
      obtain ⟨r, hr, hr_max⟩ := Metric.mem_nhds_iff.mp hloc_max
      set h := min (δ' / 2) (r / 2)
      have hh : 0 < h := lt_min (half_pos hδ') (half_pos hr)
      have hmono : StrictMonoOn f (Icc s₀ (s₀ + h)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s₀ (s₀ + h)) hfc.continuousOn fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hfd s).deriv]
        refine hδ'_prop ⟨?_, hs.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have : s - s₀ < h := by linarith [hs.2]
        exact this.trans_le ((min_le_left _ _).trans (by linarith))
      have hgt_max : f s₀ < f (s₀ + h) :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hle_max' : f (s₀ + h) ≤ f s₀ := hr_max (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact (min_le_right _ _).trans_lt (half_lt_self hr))
      linarith
  -- Perturbation bound `|e^{μ(q)} λ_c(q) u| ≤ |c| / (1 + q₀² + q₁²)` for any `|u| ≤ 1`:
  have hpert : ∀ (q : R2) (u : ℝ), |u| ≤ 1 →
      |Real.exp (hypConfFactor ε q) * magDecayField c q * u| ≤
        |c| / (1 + (q 0) ^ 2 + (q 1) ^ 2) := fun q u hu => by
    set r2 : ℝ := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have heq : |Real.exp (hypConfFactor ε q) * magDecayField c q * u| =
        Real.exp (hypConfFactor ε q) * (|c| / r2 ^ 2) * |u| := by
      unfold magDecayField
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (pow_pos hr2_pos 2)]
    rw [heq]
    have h1 : Real.exp (hypConfFactor ε q) * (|c| / r2 ^ 2) ≤ |c| / r2 := by
      calc Real.exp (hypConfFactor ε q) * (|c| / r2 ^ 2)
          ≤ r2 * (|c| / r2 ^ 2) :=
            mul_le_mul_of_nonneg_right (hyp_exp_le_one_add_r2 hε hε_le q) (by positivity)
        _ = |c| / r2 := by field_simp [hr2_pos.ne']
    calc Real.exp (hypConfFactor ε q) * (|c| / r2 ^ 2) * |u|
        ≤ (|c| / r2) * 1 := mul_le_mul h1 hu (abs_nonneg u) (by positivity)
      _ = |c| / r2 := mul_one _
  constructor
  · refine hmax_princ x (fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
      hxd ?_ h10 h20
    intro s h0
    have hcos0 : Real.cos (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hxdd_crit s hcos0
    rw [d2_hypConfFactor_0] at hdd
    set q := xy2 (γ s)
    set r2 : ℝ := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hpb := abs_le.mp (hpert q (Real.sin (θ s)) (Real.abs_sin_le_one (θ s)))
    have hq0 : q 0 = x s := xy2_apply_0' (γ s)
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · refine mul_pos (Real.exp_pos _) ?_
      have hnum : |c| < 2 * ε * q 0 := by rw [hq0]; nlinarith
      have hdiv : |c| / r2 < 2 * ε * q 0 / r2 := div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.2]
    · refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      have hnum : 2 * ε * q 0 < -|c| := by rw [hq0]; nlinarith
      have hdiv : 2 * ε * q 0 / r2 < -(|c| / r2) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.1]
  · refine hmax_princ y (fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))
      hyd ?_ h11 h21
    intro s h0
    have hsin0 : Real.sin (θ s) = 0 := (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hdd := hydd_crit s hsin0
    rw [d2_hypConfFactor_1] at hdd
    set q := xy2 (γ s)
    set r2 : ℝ := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hpb := abs_le.mp (hpert q (Real.cos (θ s)) (Real.abs_cos_le_one (θ s)))
    have hq1 : q 1 = y s := xy2_apply_1' (γ s)
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · refine mul_pos (Real.exp_pos _) ?_
      have hnum : |c| < 2 * ε * q 1 := by rw [hq1]; nlinarith
      have hdiv : |c| / r2 < 2 * ε * q 1 / r2 := div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.1]
    · refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      have hnum : 2 * ε * q 1 < -|c| := by rw [hq1]; nlinarith
      have hdiv : 2 * ε * q 1 / r2 < -(|c| / r2) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.2]

private lemma magDecay_Rdd_lower_bound {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    (hc_half : |c| ≤ 1 / 2) {x y th : ℝ} (hxL : |x| ≤ L) (hyL : |y| ≤ L) :
    (1 / 4) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) ≤
      Real.exp (-2 * hypConfFactor ε (mk2 x y)) *
        (1 + 2 * ε / (1 + (x ^ 2 + y ^ 2)) *
          ((-x * Real.sin th + y * Real.cos th) ^ 2 - (x * Real.cos th + y * Real.sin th) ^ 2) +
          Real.exp (hypConfFactor ε (mk2 x y)) * magDecayField c (mk2 x y) *
            (-x * Real.sin th + y * Real.cos th)) := by
  set r2 : ℝ := x ^ 2 + y ^ 2
  set u_par : ℝ := x * Real.cos th + y * Real.sin th
  set u_perp : ℝ := -x * Real.sin th + y * Real.cos th
  have hr_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hpos_r : 0 < 1 + r2 := by linarith
  have hlag : u_par ^ 2 + u_perp ^ 2 = r2 := by
    dsimp only [r2, u_par, u_perp]
    linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq th
  have hpar_le : u_par ^ 2 ≤ r2 := by linarith [sq_nonneg u_perp]
  have hbrack1 : 1 / 2 ≤ 1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) := by
    have h1 : -r2 ≤ u_perp ^ 2 - u_par ^ 2 := by linarith [sq_nonneg u_perp]
    have h2 : 2 * ε * r2 / (1 + r2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos_r]
      have h2e : 2 * ε ≤ 1 / 2 := by linarith
      calc 2 * ε * r2 ≤ (1 / 2) * r2 := mul_le_mul_of_nonneg_right h2e hr_nn
        _ ≤ (1 / 2) * (1 + r2) := by linarith
    have h3 : 2 * ε / (1 + r2) * (-r2) ≤ 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * ε / (1 + r2) * (-r2) = -(2 * ε * r2 / (1 + r2)) := by ring
    linarith
  have hmag_pert : |Real.exp (hypConfFactor ε (mk2 x y)) *
      magDecayField c (mk2 x y) * u_perp| ≤ 1 / 4 := by
    have hup : |u_perp| ≤ (1 + r2) / 2 := by
      have hsq : u_perp ^ 2 ≤ r2 := by linarith [sq_nonneg u_par]
      have hlin : r2 ≤ ((1 + r2) / 2) ^ 2 := by nlinarith [sq_nonneg (r2 - 1)]
      exact abs_le_of_sq_le_sq (hsq.trans hlin) (by linarith)
    have heq_r2 : 1 + (mk2 x y 0) ^ 2 + (mk2 x y 1) ^ 2 = 1 + r2 := by
      simp [mk2, r2]; ring
    have he_le : Real.exp (hypConfFactor ε (mk2 x y)) ≤ 1 + r2 := by
      rw [← heq_r2]; exact hyp_exp_le_one_add_r2 hε hε_le (mk2 x y)
    have habs : |Real.exp (hypConfFactor ε (mk2 x y)) *
        magDecayField c (mk2 x y) * u_perp| =
        Real.exp (hypConfFactor ε (mk2 x y)) * (|c| / (1 + r2) ^ 2) * |u_perp| := by
      unfold magDecayField
      rw [heq_r2, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
        abs_of_pos (pow_pos hpos_r 2)]
    rw [habs]
    calc Real.exp (hypConfFactor ε (mk2 x y)) * (|c| / (1 + r2) ^ 2) * |u_perp|
        ≤ (1 + r2) * (|c| / (1 + r2) ^ 2) * ((1 + r2) / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right he_le (by positivity)) hup
            (abs_nonneg _) (by positivity)
      _ = |c| / 2 := by field_simp [hpos_r.ne']
      _ ≤ 1 / 4 := by linarith
  have hmag_ge : -(1 / 4 : ℝ) ≤ Real.exp (hypConfFactor ε (mk2 x y)) *
      magDecayField c (mk2 x y) * u_perp := (abs_le.mp hmag_pert).1
  have hr2_le : r2 ≤ 2 * L ^ 2 := by
    have h1 : x ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hxL)
    have h2 : y ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hyL)
    dsimp only [r2]; linarith
  have hexp_ge : Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) ≤
      Real.exp (-2 * hypConfFactor ε (mk2 x y)) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (1 + r2) ≤ Real.log (1 + 2 * L ^ 2) :=
      Real.log_le_log hpos_r (by linarith)
    have heq_μ : hypConfFactor ε (mk2 x y) = ε * Real.log (1 + r2) := by
      unfold hypConfFactor; congr 2; simp [mk2, r2]; ring
    rw [heq_μ]
    have hmul : 2 * ε * Real.log (1 + r2) ≤ 2 * ε * Real.log (1 + 2 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  calc (1 / 4) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2)))
      ≤ (1 / 4) * Real.exp (-2 * hypConfFactor ε (mk2 x y)) :=
        mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
    _ = Real.exp (-2 * hypConfFactor ε (mk2 x y)) * (1 / 4) := mul_comm _ _
    _ ≤ Real.exp (-2 * hypConfFactor ε (mk2 x y)) *
          (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) +
            Real.exp (hypConfFactor ε (mk2 x y)) * magDecayField c (mk2 x y) * u_perp) :=
        mul_le_mul_of_nonneg_left (by linarith [hbrack1, hmag_ge]) (Real.exp_pos _).le

private lemma magDecay_Rdd_alg (E ε x y c_th s_th lam : ℝ) (h1 : 1 + (x ^ 2 + y ^ 2) ≠ 0)
    (hsc : c_th ^ 2 + s_th ^ 2 = 1) :
    E * -(E * (2 * ε * x / (1 + x ^ 2 + y ^ 2) * c_th + 2 * ε * y / (1 + x ^ 2 + y ^ 2) * s_th)) *
        (x * c_th + y * s_th) +
      E * (E * c_th * c_th +
            x * (-s_th * (E * (-(2 * ε * x / (1 + x ^ 2 + y ^ 2)) * s_th +
                2 * ε * y / (1 + x ^ 2 + y ^ 2) * c_th) + lam)) +
          (E * s_th * s_th +
            y * (c_th * (E * (-(2 * ε * x / (1 + x ^ 2 + y ^ 2)) * s_th +
                2 * ε * y / (1 + x ^ 2 + y ^ 2) * c_th) + lam)))) =
      (E * E) * (1 + 2 * ε / (1 + (x ^ 2 + y ^ 2)) *
        ((-x * s_th + y * c_th) ^ 2 - (x * c_th + y * s_th) ^ 2)) +
      E * lam * (-x * s_th + y * c_th) := by
  have hden : 1 + x ^ 2 + y ^ 2 = 1 + (x ^ 2 + y ^ 2) := by ring
  rw [hden]
  field_simp [h1]
  linear_combination E ^ 2 * (1 + (x ^ 2 + y ^ 2)) * hsc

/-- **Uniform Magnetic Escape Time for `(hypConfFactor ε, magDecayField c)`:**
holds for ALL `0 < ε ≤ 1/4`, `L > 0`, `|c| ≤ 1/2`, and `|c| < ε * L` with explicit escape time
`T = √(32 * L² * exp(2 ε log(1 + 2 L²))) + 1`! -/
theorem magDecay_uniform_escape {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    (hc_half : |c| ≤ 1 / 2) (hc_conv : |c| < ε * L)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor ε) (magDecayField c) p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField (hypConfFactor ε) (magDecayField c))) :
    HasUniformMagEscapeTime L
      (Real.sqrt (32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) hM hKLip := by
  set c₀ : ℝ := (1 / 4) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2)))
  have hc₀ : 0 < c₀ := by positivity
  set T : ℝ := Real.sqrt (32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1
  refine ⟨by positivity, fun p hp0 hp1 t ht ⟨hin0, hin1⟩ => ?_⟩
  let γ : ℝ → R3 := fun s => magGeodesicFlow2D hM hKLip s p
  let x : ℝ → ℝ := fun s => (γ s) 0
  let y : ℝ → ℝ := fun s => (γ s) 1
  let θ : ℝ → ℝ := fun s => (γ s) 2
  have hstay : ∀ s ∈ uIcc 0 t, |x s| ≤ L ∧ |y s| ≤ L := fun s hs => by
    have hgt : ∀ a : ℝ, L < a → |x s| < a ∧ |y s| < a := fun a ha => by
      have hca : |c| < 2 * ε * a := by nlinarith
      have hconv_a := magDecay_convex_square hε hε_le (hL.trans ha) hca hM hKLip
      have h0x : |xy2 (magGeodesicFlow2D hM hKLip 0 p) 0| < a := by
        rw [magGeodesicFlow2D, odeGlobalFlow_zero]; exact hp0.trans_lt ha
      have h0y : |xy2 (magGeodesicFlow2D hM hKLip 0 p) 1| < a := by
        rw [magGeodesicFlow2D, odeGlobalFlow_zero]; exact hp1.trans_lt ha
      have htx : |xy2 (magGeodesicFlow2D hM hKLip t p) 0| < a := hin0.trans (by linarith)
      have hty : |xy2 (magGeodesicFlow2D hM hKLip t p) 1| < a := hin1.trans (by linarith)
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        exact hconv_a p 0 t s hs.1 hs.2 h0x h0y htx hty
      · rw [uIcc_of_ge ht0] at hs
        exact hconv_a p t 0 s hs.1 hs.2 htx hty h0x h0y
    exact ⟨le_of_forall_pos_le_add fun δ hδ => (hgt (L + δ) (by linarith)).1.le,
      le_of_forall_pos_le_add fun δ hδ => (hgt (L + δ) (by linarith)).2.le⟩
  let R : ℝ → ℝ := fun s => (1 / 2) * (x s ^ 2 + y s ^ 2)
  let R' : ℝ → ℝ := fun s => Real.exp (-hypConfFactor ε (xy2 (γ s))) *
    (x s * Real.cos (θ s) + y s * Real.sin (θ s))
  have hxd : ∀ s, HasDerivAt x (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hKLip p s)
      simpa [Function.comp_def, x, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hyd : ∀ s, HasDerivAt y (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s :=
    fun s => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        s (odeGlobalFlow_hasDerivAt hM hKLip p s)
      simpa [Function.comp_def, y, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hθd : ∀ s, HasDerivAt θ (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
      (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
        d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s)) +
      magDecayField c (xy2 (γ s))) s := fun s => by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      s (odeGlobalFlow_hasDerivAt hM hKLip p s)
    simpa [Function.comp_def, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
  have hμd : ∀ s, HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
      (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
        (d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) +
          d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s))) s := fun s => by
    have hxy_lin : (fun τ => xy2 (γ τ)) = fun τ => x τ • e2 0 + y τ • e2 1 := by
      funext τ; ext j; fin_cases j <;> simp [xy2, mk2, x, y, e2]
    have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
        ((Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
          (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1) s := by
      rw [hxy_lin]; exact ((hxd s).smul_const (e2 0)).add ((hyd s).smul_const (e2 1))
    have hcomp :=
      ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      s hxy_d
    refine hcomp.congr_deriv ?_
    rw [map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
  have hRd : ∀ s, HasDerivAt R (R' s) s := fun s => by
    have h := (((hxd s).pow 2).add ((hyd s).pow 2)).const_mul (1 / 2)
    refine h.congr_deriv ?_; dsimp only [R']; ring
  have hRdd_ge : ∀ s ∈ uIcc 0 t, ∃ d : ℝ, c₀ ≤ d ∧ HasDerivAt R' d s := by
    intro s hs
    have h1 := ((hμd s).neg.exp).mul
      (((hxd s).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))).add
        ((hyd s).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))))
    set r2 : ℝ := x s ^ 2 + y s ^ 2
    set u_par : ℝ := x s * Real.cos (θ s) + y s * Real.sin (θ s)
    set u_perp : ℝ := -x s * Real.sin (θ s) + y s * Real.cos (θ s)
    have hval : ∃ d, d = Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
        (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) +
          Real.exp (hypConfFactor ε (xy2 (γ s))) * magDecayField c (xy2 (γ s)) * u_perp) ∧
        HasDerivAt R' d s := by
      refine ⟨_, rfl, h1.congr_deriv ?_⟩
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [d2_hypConfFactor_0, d2_hypConfFactor_1]
      simp only [xy2_apply_0', xy2_apply_1']
      have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          Real.exp (-hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          Real.exp (hypConfFactor ε (xy2 (γ s))) = Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have halg := magDecay_Rdd_alg (Real.exp (-hypConfFactor ε (xy2 (γ s)))) ε
        (x s) (y s) (Real.cos (θ s)) (Real.sin (θ s)) (magDecayField c (xy2 (γ s)))
        (by dsimp only [x, y]; nlinarith [sq_nonneg ((γ s) 0), sq_nonneg ((γ s) 1)])
        (Real.cos_sq_add_sin_sq (θ s))
      rw [halg]
      linear_combination (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2)) * hexp2 -
        (magDecayField c (xy2 (γ s)) * u_perp) * hexp1
    obtain ⟨d, hd_eq, hd_has⟩ := hval
    refine ⟨d, ?_, hd_has⟩
    rw [hd_eq]
    obtain ⟨hxL, hyL⟩ := hstay s hs
    have hxy_eq : xy2 (γ s) = mk2 (x s) (y s) := by
      ext j; fin_cases j <;> simp [xy2, mk2, x, y]
    rw [hxy_eq]
    exact magDecay_Rdd_lower_bound hε hε_le hL hc_half hxL hyL
  -- Identical convexity bound on `g(s) = R s - (c₀ / 2) * s * (s - t)`:
  let g : ℝ → ℝ := fun s => R s - (c₀ / 2) * s * (s - t)
  let g' : ℝ → ℝ := fun s => R' s - (c₀ / 2) * (2 * s - t)
  have hgd : ∀ s, HasDerivAt g (g' s) s := fun s => by
    have hq : HasDerivAt (fun τ : ℝ => (c₀ / 2) * τ * (τ - t)) ((c₀ / 2) * (2 * s - t)) s := by
      have h := ((hasDerivAt_id s).const_mul (c₀ / 2)).mul ((hasDerivAt_id s).sub_const t)
      refine h.congr_deriv ?_; simp only [id_eq]; ring
    exact (hRd s).sub hq
  have hg'_mono : MonotoneOn g' (uIcc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_uIcc 0 t)
      (continuous_iff_continuousAt.mpr fun s => by
        by_cases hs : s ∈ uIcc 0 t
        · obtain ⟨_, _, hd⟩ := hRdd_ge s hs
          exact (hd.sub
            (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (c₀ / 2))).continuousAt
        · have hRc : Continuous R' := by
            have hγc : Continuous γ := (odeGlobalFlow_continuous hM hKLip).comp
              (continuous_const.prodMk continuous_id)
            have hxc : Continuous x :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hγc
            have hyc : Continuous y :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hγc
            have hθc : Continuous θ :=
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hγc
            exact (Real.continuous_exp.comp (((hypConfFactor_contDiff ε).continuous.comp
              (contDiff_xy2.continuous.comp hγc)).neg)).mul
              ((hxc.mul (Real.continuous_cos.comp hθc)).add
                (hyc.mul (Real.continuous_sin.comp hθc)))
          exact (hRc.sub (continuous_const.mul
            ((continuous_const.mul continuous_id).sub continuous_const))).continuousAt
      ).continuousOn
      (fun s hs => by
        obtain ⟨d, _, hd⟩ := hRdd_ge s (interior_subset hs)
        exact (hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul
          (c₀ / 2))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        obtain ⟨d, hd_ge, hd⟩ := hRdd_ge s (interior_subset hs)
        have hdd : HasDerivAt g' (d - (c₀ / 2) * (2 * 1)) s :=
          hd.sub (((hasDerivAt_id s).const_mul 2 |>.sub_const t).const_mul (c₀ / 2))
        rw [hdd.deriv]; linarith)
  have hderiv_g : deriv g = g' := funext fun s => (hgd s).deriv
  have hg_conv : ConvexOn ℝ (uIcc 0 t) g :=
    MonotoneOn.convexOn_of_deriv (convex_uIcc 0 t)
      (continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt).continuousOn
      (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
      (by rw [hderiv_g]; exact hg'_mono.mono interior_subset)
  have hmid_le : g (t / 2) ≤ (1 / 2) * g 0 + (1 / 2) * g t := by
    have h0_mem : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
    have ht_mem : t ∈ uIcc 0 t := right_mem_uIcc
    have h := hg_conv.2 h0_mem ht_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa [smul_eq_mul, mul_zero, zero_add, div_eq_inv_mul] using h
  have hR0_le : R 0 ≤ L ^ 2 := by
    dsimp only [R, x, y, γ, magGeodesicFlow2D]; rw [odeGlobalFlow_zero]
    have h1 : (p 0) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hp0)
    have h2 : (p 1) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hp1)
    linarith
  have hRt_le : R t ≤ L ^ 2 := by
    dsimp only [R, x, y]
    have h1 : (x t) ^ 2 ≤ L ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hL]; exact (hin0.trans (by linarith)).le)
    have h2 : (y t) ^ 2 ≤ L ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hL]; exact (hin1.trans (by linarith)).le)
    linarith
  have hRmid_nn : 0 ≤ R (t / 2) := by dsimp only [R]; positivity
  have hg0 : g 0 = R 0 := by dsimp only [g]; ring
  have hgt : g t = R t := by dsimp only [g]; ring
  have hgmid : g (t / 2) = R (t / 2) + (c₀ / 8) * t ^ 2 := by dsimp only [g]; ring
  have ht2_le : (c₀ / 8) * t ^ 2 ≤ L ^ 2 := by linarith
  have ht2_bound : t ^ 2 ≤ 32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) := by
    have hexp_inv : Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) *
        Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right ht2_le
      (show 0 ≤ 32 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) by positivity)
    have hlhs : (c₀ / 8) * t ^ 2 * (32 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) = t ^ 2 := by
      dsimp only [c₀]
      calc (1 / 4 * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) / 8) * t ^ 2 *
            (32 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)))
          = t ^ 2 * (Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) *
              Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) := by ring
        _ = t ^ 2 := by rw [hexp_inv, mul_one]
    linarith
  have hT_sq : 32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) < T ^ 2 := by
    dsimp only [T]
    have hnn : 0 ≤ 32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)) := by positivity
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2)))]
  have hge_sq : T ^ 2 ≤ t ^ 2 :=
    sq_le_sq.mpr ((abs_of_pos (by dsimp only [T]; positivity)).trans_le ht)
  linarith

/-- **Non-Vacuous Curved Strictly Negative Magnetic Curvature Witness (`λ ≠ 0`, `K_mag < 0`):**
For ANY `0 < ε ≤ 1/4`, ANY `L > 0`, and ANY nonzero `c` satisfying
`|c| ≤ min (ε / (2 * Real.exp (ε * Real.log (1 + L ^ 2 / 2)))) (min (ε * L / 2) (1 / 2))`:
ALL hypotheses of `magGeodesic_flow_transport_solution_of_vanishing_xray`,
`magnetic_xray_injective_integral_data_2D`, and `magnetic_xray_injective_integral_data_3D`
are explicitly satisfied on the genuinely curved (`K_mag < 0`), genuinely magnetic (`λ_c ≠ 0`)
domain `(Q_L, e^{2 μ_ε} I₂, λ_c)`! -/
theorem curved_mag_satisfies_flow_hypotheses {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hL : 0 < L)
    (hc_curv : |c| ≤ ε / Real.exp (ε * Real.log (1 + L ^ 2 / 2)))
    (hc_conv : |c| < ε * L) (hc_half : |c| ≤ 1 / 2) :
    ∃ (M K : ℝ≥0)
      (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor ε) (magDecayField c) p‖ ≤ M)
      (hKLip : LipschitzWith K (magGeodesicVecField (hypConfFactor ε) (magDecayField c))),
      IsBoundedContDiff 3 (magGeodesicVecField (hypConfFactor ε) (magDecayField c)) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ θ : ℝ,
        magCurv2D (hypConfFactor ε) (magDecayField c) (mk3 x y θ) < 0) ∧
      IsMagConvexSquare (L / 2) hM hKLip ∧
      HasUniformMagEscapeTime L
        (Real.sqrt (32 * L ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * L ^ 2))) + 1) hM hKLip := by
  obtain ⟨_, _, _, _, hWg, _, _, _⟩ := hypConfFactor_satisfies_flow_hypotheses hε hε_le hL
  have hWl := magDecay_isBoundedContDiff_vec c
  have hW_bd : IsBoundedContDiff 3 (magGeodesicVecField (hypConfFactor ε) (magDecayField c)) := by
    have hsplit : magGeodesicVecField (hypConfFactor ε) (magDecayField c) =
        geodesicVecField (hypConfFactor ε) +
          (fun p : R3 => mk3 0 0 (magDecayField c (xy2 p))) :=
      funext (magGeodesicVecField_eq_add _ _)
    rw [hsplit]
    refine ⟨hWg.1.add hWl.1, fun k hk => ?_⟩
    obtain ⟨Cg, hCg⟩ := hWg.2 k hk
    obtain ⟨Cl, hCl⟩ := hWl.2 k hk
    refine ⟨Cg + Cl, fun p => ?_⟩
    rw [iteratedFDeriv_add_apply (hWg.1.of_le (by exact_mod_cast hk)).contDiffAt
      (hWl.1.of_le (by exact_mod_cast hk)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (hCg p) (hCl p))
  obtain ⟨M, K, hM, hKLip⟩ := isBoundedContDiff_bounds (by norm_num) hW_bd
  have hca : |c| < 2 * ε * (L / 2) := by linarith
  exact ⟨M, K, hM, hKLip, hW_bd,
    magCurv2D_hypConfFactor_decay_neg hε hε_le hL hc_curv,
    magDecay_convex_square hε hε_le (half_pos hL) hca hM hKLip,
    magDecay_uniform_escape hε hε_le hL hc_half hc_conv hM hKLip⟩

/-- **Concrete Non-Zero Curved Magnetic Witness (`ε = 1/4, L = 1, c = 1/8`):**
exhibits an explicit nonzero spatially varying magnetic field `λ_{1/8}(0) = 1/8 ≠ 0` on the
strictly negatively curved conformal square `(Q₁, e^{2 μ_{1/4}} I₂)` satisfying ALL flow,
convexity, uniform escape, and strictly negative magnetic curvature hypotheses! -/
theorem concrete_curved_mag_witness :
    magDecayField (1 / 8) (mk2 0 0) ≠ 0 ∧
    ∃ (M K : ℝ≥0)
      (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor (1 / 4)) (magDecayField (1 / 8)) p‖ ≤ M)
      (hKLip :
        LipschitzWith K (magGeodesicVecField (hypConfFactor (1 / 4)) (magDecayField (1 / 8)))),
      IsBoundedContDiff 3 (magGeodesicVecField (hypConfFactor (1 / 4)) (magDecayField (1 / 8))) ∧
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ θ : ℝ,
        magCurv2D (hypConfFactor (1 / 4)) (magDecayField (1 / 8)) (mk3 x y θ) < 0) ∧
      IsMagConvexSquare ((1 : ℝ) / 2) hM hKLip ∧
      HasUniformMagEscapeTime 1
        (Real.sqrt (32 * (1 : ℝ) ^ 2 * Real.exp (2 * (1 / 4 : ℝ) * Real.log (1 + 2 * (1 : ℝ) ^ 2)))
          + 1) hM hKLip := by
  refine ⟨by unfold magDecayField; norm_num [mk2], ?_⟩
  have hcurv : |(1 / 8 : ℝ)| ≤
      (1 / 4 : ℝ) / Real.exp ((1 / 4 : ℝ) * Real.log (1 + (1 : ℝ) ^ 2 / 2)) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    rw [le_div_iff₀ (Real.exp_pos _)]
    have hlog_le : (1 / 4 : ℝ) * Real.log (1 + (1 : ℝ) ^ 2 / 2) ≤ Real.log 2 := by
      have h1 : Real.log (1 + (1 : ℝ) ^ 2 / 2) ≤ Real.log 2 :=
        Real.log_le_log (by norm_num) (by norm_num)
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_le : Real.exp ((1 / 4 : ℝ) * Real.log (1 + (1 : ℝ) ^ 2 / 2)) ≤ 2 := by
      calc Real.exp ((1 / 4 : ℝ) * Real.log (1 + (1 : ℝ) ^ 2 / 2))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = 2 := Real.exp_log (by norm_num)
    linarith
  exact curved_mag_satisfies_flow_hypotheses (by norm_num) le_rfl (by norm_num) hcurv
    (by rw [abs_of_pos (by norm_num)]; norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)

end CurvedMagConvexEscape

end MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D
