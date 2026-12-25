/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D

/-!
# Positive-Curvature Magnetic Liouville-Poincaré Rigidity & Larmor Action Rigidity (2D & 3D)

This module breaks the `K_mag ≤ 0` barrier in magnetic X-ray tomography and magnetic boundary
action rigidity, establishing end-to-end 2D and 3D injectivity and deformation rigidity for
**genuinely positive magnetic curvature (`K_mag > 0`)** up to the quantitative conjugate-point
threshold `κ * T² < 1` (with ZERO assumed transport solution `u` and ZERO assumed Poincaré
constant `C_P`)!

## Main Results
1. `magLiouville_divergence_flux_2D`: Exact magnetic Liouville divergence theorem for ANY `C²`
   conformal metric `e^{2μ} I₂` and ANY `C¹` magnetic intensity `λ` (`∂_θ λ = 0` preserves
   Liouville measure `e^{2μ} dx dy dθ`).
2. `liouville_invariance_magGeodesicFlow_2D`: Exact Liouville volume preservation of any smooth
   curved magnetic geodesic flow `magGeodesicFlow2D`.
3. `curved_mag_geodesic_poincare_2D`: Universal curved magnetic Poincaré inequality
   `smNormSq L μ v ≤ T² * smNormSq L μ (magVfX μ lam v)` for EVERY `C²` `IsPestovAdmissible L v`
   under uniform magnetic escape time `T` (NO curvature sign assumption!).
4. `magnetic_xray_injective_positive_curv_2D` & `magnetic_xray_injective_positive_curv_3D`:
   End-to-end 2D and 3D magnetic solenoidal injectivity from vanishing magnetic geodesic integral
   data under `K_mag ≤ κ` with `κ * T² < 1` (allowing strictly positive `K_mag > 0`!).
5. `magBoundaryAction_deformation_rigidity_positive_curv_2D` & `3D`:
   Deformation boundary action rigidity in the strictly positive magnetic curvature regime
   `K_mag ≤ κ`, `κ * T² < 1`.
6. `concrete_positive_mag_curv_witness`: Explicit non-vacuous **strictly positive magnetic
   curvature (`K_mag(0, 0, π/2) = +3/1250 > 0`)** witness `(μ = hypConfFactor (1/500),
   α = (0, posMagPot1 (1/10000) 10), λ = posMagField (1/500) (1/10000) 10)` on `Q₁` satisfying ALL
   flow, convexity, uniform escape (`T ≤ 7`), and threshold (`(9/500) * T² < 1`) hypotheses!
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace BigOperators
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (Rd)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3 e2)
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.MagneticXRayRigidity3D
open MathlibExt.Analysis.Scattering.MagneticGeodesicFlowXRayPassage2D3D
open MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D

namespace MathlibExt.Analysis.Scattering.MagneticLensRigidity3D

/-! ## Section 1: Exact Magnetic Liouville Divergence, Volume Preservation & Poincaré Inequality -/

section MagLiouvillePoincare

/-- **Exact Magnetic Liouville Divergence Theorem:**
Because the magnetic Lorentz force `λ(x, y) ∂_θ` has `∂_θ(λ(x, y)) = 0`, adding any smooth
magnetic field `λ : R2 → ℝ` preserves the Liouville measure `e^{2μ} dx dy dθ` identically:
`∫_{Q_L × [-π, π]} (X_{μ,λ} h) e^{2μ} = geodesicBdryFlux L μ h`. -/
theorem magLiouville_divergence_flux_2D (L : ℝ) {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    {lam : R2 → ℝ} (_hlam : Continuous lam)
    {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : ∀ x y θ, h (mk3 x y (θ + 2 * Real.pi)) = h (mk3 x y θ)) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      magVfX μ lam h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) = geodesicBdryFlux L μ h := by
  have hmk3 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) := by
    change Continuous ((WithLp.toLp 2) ∘ fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2])
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  have hmk2 : Continuous (fun q : ℝ × ℝ => mk2 q.1 q.2) := by
    change Continuous ((WithLp.toLp 2) ∘ fun q : ℝ × ℝ => ![q.1, q.2])
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hfd_c : Continuous (fderiv ℝ h) :=
    (hh.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuous
  have hV_c : Continuous (vfV h) := by
    unfold vfV dR
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp hfd_c
  have hX_c : Continuous (vfX μ h) := by
    have hfun : vfX μ h = fun p => fderiv ℝ h p (geodesicVecField μ p) := funext fun p => by
      have hvec : geodesicVecField μ p =
          (Real.exp (-μ (xy2 p)) * Real.cos (p 2)) • b3 0 +
          (Real.exp (-μ (xy2 p)) * Real.sin (p 2)) • b3 1 +
          (Real.exp (-μ (xy2 p)) *
            (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2))) • b3 2 := by
        ext j; fin_cases j <;> simp [geodesicVecField, mk3, b3]
      rw [hvec]; unfold vfX dR
      simp only [map_add, map_smul, smul_eq_mul]; ring
    rw [hfun]
    have hW_c : Continuous (geodesicVecField μ) := by
      have hE : Continuous (fun p : R3 => Real.exp (-μ (xy2 p))) :=
        Real.continuous_exp.comp ((hμ.continuous.comp contDiff_xy2.continuous).neg)
      have hc : Continuous (fun p : R3 => Real.cos (p 2)) :=
        Real.continuous_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hs : Continuous (fun p : R3 => Real.sin (p 2)) :=
        Real.continuous_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hμ_fd : Continuous (fderiv ℝ μ) :=
        (hμ.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuous
      have hd0 : Continuous (d2 0 μ) :=
        (ContinuousLinearMap.apply ℝ ℝ (e2 0)).continuous.comp hμ_fd
      have hd1 : Continuous (d2 1 μ) :=
        (ContinuousLinearMap.apply ℝ ℝ (e2 1)).continuous.comp hμ_fd
      have hcomp : geodesicVecField μ = (fun p : R3 => mk3
          (Real.exp (-μ (xy2 p)) * Real.cos (p 2))
          (Real.exp (-μ (xy2 p)) * Real.sin (p 2))
          (Real.exp (-μ (xy2 p)) *
            (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)))) := rfl
      rw [hcomp]
      exact hmk3.comp (((hE.mul hc).prodMk (hE.mul hs)).prodMk
        (hE.mul ((((hd0.comp contDiff_xy2.continuous).neg).mul hs).add
          ((hd1.comp contDiff_xy2.continuous).mul hc))))
    exact isBoundedBilinearMap_apply.continuous.comp (hfd_c.prodMk hW_c)
  -- For every fixed `(x, y)`, the θ-integral of `lam(x, y) * vfV h(x, y, θ) * exp(2μ)` vanishes!
  have hθ_van : ∀ x y : ℝ,
      (∫ θ in (-Real.pi)..Real.pi,
        magVfX μ lam h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) =
      ∫ θ in (-Real.pi)..Real.pi,
        vfX μ h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := by
    intro x y
    have hsplit : ∀ θ : ℝ,
        magVfX μ lam h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) =
        vfX μ h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) +
        (lam (mk2 x y) * Real.exp (2 * μ (mk2 x y))) * vfV h (mk3 x y θ) := fun θ => by
      have hxy : xy2 (mk3 x y θ) = mk2 x y := by ext j; fin_cases j <;> simp [xy2, mk2, mk3]
      unfold magVfX; rw [hxy]; ring
    simp_rw [hsplit]
    have hθ_mk : Continuous (fun θ : ℝ => mk3 x y θ) :=
      hmk3.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
    have hint1 : IntervalIntegrable (fun θ => vfX μ h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
        volume (-Real.pi) Real.pi :=
      ((hX_c.comp hθ_mk).mul continuous_const).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun θ => (lam (mk2 x y) * Real.exp (2 * μ (mk2 x y))) * vfV h (mk3 x y θ))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hV_c.comp hθ_mk)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hV_int : ∫ θ in (-Real.pi)..Real.pi, vfV h (mk3 x y θ) = 0 := by
      have hderiv : ∀ θ : ℝ, HasDerivAt (fun τ => h (mk3 x y τ)) (vfV h (mk3 x y θ)) θ :=
        fun θ => by
        have hline : HasDerivAt (fun τ => mk3 x y θ + (τ - θ) • b3 2) (b3 2) θ := by
          simpa using (((hasDerivAt_id θ).sub_const θ).smul_const (b3 2)).const_add (mk3 x y θ)
        have hmk : (fun τ => h (mk3 x y τ)) = fun τ => h (mk3 x y θ + (τ - θ) • b3 2) := by
          funext τ; congr 1; ext j; fin_cases j <;> simp [mk3, b3]
        rw [hmk]
        have hfd := (hh.differentiable (by norm_num) (mk3 x y θ)).hasFDerivAt
        have hline' : HasDerivAt (fun τ => mk3 x y θ + (τ - θ) • b3 2) (b3 2) θ := hline
        have hcomp := (by simpa [sub_self, zero_smul, add_zero] using hfd :
          HasFDerivAt h (fderiv ℝ h (mk3 x y θ)) (mk3 x y θ + (θ - θ) • b3 2)).comp_hasDerivAt
          θ hline'
        simpa [Function.comp_def, vfV, dR] using hcomp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
        (fun θ _ => hderiv θ) ((hV_c.comp hθ_mk).intervalIntegrable _ _)
      have hper_pi : h (mk3 x y Real.pi) = h (mk3 x y (-Real.pi)) := by
        have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
        conv_lhs => rw [hpi]
        exact hper x y (-Real.pi)
      rw [hftc, hper_pi, sub_self]
    rw [hV_int, mul_zero, add_zero]
  simp_rw [hθ_van]
  exact liouville_divergence_flux_2D L hμ hh hper

private lemma magFlow_displacement_le {μ lam : R2 → ℝ} {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam)) (p : R3) (t : ℝ) :
    ‖magGeodesicFlow2D hM hKLip t p - p‖ ≤ (M : ℝ) * |t| := by
  have hdiff : ∀ s ∈ Set.uIcc 0 t,
      HasDerivWithinAt (fun τ => magGeodesicFlow2D hM hKLip τ p)
        (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip s p)) (Set.uIcc 0 t) s :=
    fun s _ => (odeGlobalFlow_hasDerivAt hM hKLip p s).hasDerivWithinAt
  have hbd : ∀ s ∈ Set.uIcc 0 t,
      ‖magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip s p)‖ ≤ (M : ℝ) := fun s _ => hM _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => hdiff s hs) hbd (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [magGeodesicFlow2D, odeGlobalFlow_zero, Real.norm_eq_abs, sub_zero] at hmvt ⊢
  exact hmvt

private lemma magBdryFlux_eq_zero {R : ℝ} {μ : R2 → ℝ} {h : R3 → ℝ}
    (hxR : ∀ y θ, h (mk3 (R / 2) y θ) = 0 ∧ h (mk3 (-R / 2) y θ) = 0)
    (hyR : ∀ x θ, h (mk3 x (R / 2) θ) = 0 ∧ h (mk3 x (-R / 2) θ) = 0) :
    geodesicBdryFlux R μ h = 0 := by
  unfold geodesicBdryFlux
  have h1 : ∀ y θ, (h (mk3 (R / 2) y θ) * Real.exp (μ (mk2 (R / 2) y)) -
      h (mk3 (-R / 2) y θ) * Real.exp (μ (mk2 (-R / 2) y))) * Real.cos θ = 0 := fun y θ => by
    rw [(hxR y θ).1, (hxR y θ).2]; ring
  have h2 : ∀ x θ, (h (mk3 x (R / 2) θ) * Real.exp (μ (mk2 x (R / 2))) -
      h (mk3 x (-R / 2) θ) * Real.exp (μ (mk2 x (-R / 2)))) * Real.sin θ = 0 := fun x θ => by
    rw [(hyR x θ).1, (hyR x θ).2]; ring
  simp [h1, h2]

private lemma hasDerivAt_int_joint_mag {a b t₀ : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ s x, HasDerivAt (fun τ => F τ x) (F' s x) s) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, F' t₀ x) t₀ := by
  have hcp : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C₀, hC₀⟩ := hcp.exists_bound_of_continuousOn hF'c.continuousOn
  have ht_open : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := a) (b := b) (μ := volume) ht_open (F := F) (F' := F') (bound := fun _ => max C₀ 0)
    (by
      filter_upwards [ht_open] with s _
      exact (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards with x hx s hs
      exact (hC₀ (s, x) ⟨⟨hs.1.le, hs.2.le⟩, Set.uIoc_subset_uIcc hx⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (by filter_upwards with x _ s _; exact hd s x)).2

private lemma integral_Icc_eq_enlarged_mag {a b A B : ℝ} (hAa : A ≤ a) (_hab : a ≤ b) (hbB : b ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : ∀ t, ¬ (a < t ∧ t < b) → g t = 0) :
    ∫ t in A..B, g t = ∫ t in a..b, g t := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable A a) (hg.intervalIntegrable a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable A b) (hg.intervalIntegrable b B)
  have hL0 : ∫ t in A..a, g t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hAa] at ht
    exact hsupp t fun ⟨ha, _⟩ => by linarith [ht.2]
  have hR0 : ∫ t in b..B, g t = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hbB] at ht
    exact hsupp t fun ⟨_, hb⟩ => by linarith [ht.1]
  linarith

private lemma continuous_mk3_mag : Continuous (fun q : ℝ × ℝ × ℝ => mk3 q.1 q.2.1 q.2.2) := by
  change Continuous ((WithLp.toLp 2) ∘ fun q : ℝ × ℝ × ℝ => ![q.1, q.2.1, q.2.2])
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma continuous_mk2_mag : Continuous (fun q : ℝ × ℝ => mk2 q.1 q.2) := by
  change Continuous ((WithLp.toLp 2) ∘ fun q : ℝ × ℝ => ![q.1, q.2])
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- **Exact Liouville Volume Preservation for Curved Magnetic Geodesic Flows:**
For ANY `L > 0`, `T > 0`, `C²` conformal exponent `μ`, continuous magnetic intensity `λ`, smooth
bounded magnetic vector field `magGeodesicVecField μ lam`, and ANY `C¹` `2π`-periodic function
`h : R3 → ℝ` vanishing outside `(-L/2, L/2)² × ℝ`: on `R = 2 * (L + M * T + 1)`, the Liouville
integral `∫_{Q_R × [-π, π]} h(φ_t(p)) e^{2 μ(p)} dp` is constant for all `t ∈ [-T, T]`! -/
theorem liouville_invariance_magGeodesicFlow_2D {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (hlam : Continuous lam) {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hW_c1 : IsBoundedContDiff 1 (magGeodesicVecField μ lam))
    {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : ∀ x y θ, h (mk3 x y (θ + 2 * Real.pi)) = h (mk3 x y θ))
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → h p = 0) :
    let R : ℝ := 2 * (L + (M : ℝ) * T + 1)
    ∀ t ∈ Set.Icc (-T) T,
      (∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
        h (magGeodesicFlow2D hM hKLip t (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))) =
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := by
  intro R
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hflow_cd1 : ContDiff ℝ 1 (fun q : R3 × ℝ => odeGlobalFlow hM hKLip q.2 q.1) :=
    odeGlobalFlow_contDiff 1 le_rfl hW_c1 hM hKLip
  have hpt_deriv : ∀ (t : ℝ) (p : R3),
      HasDerivAt (fun s => h (magGeodesicFlow2D hM hKLip s p))
        (fderiv ℝ h (magGeodesicFlow2D hM hKLip t p)
          (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip t p))) t := fun t p =>
    ((hh.differentiable (by norm_num) (magGeodesicFlow2D hM hKLip t p)).hasFDerivAt).comp_hasDerivAt
      t (odeGlobalFlow_hasDerivAt hM hKLip p t)
  have hpt_eq_magVfX : ∀ (t : ℝ) (p : R3),
      fderiv ℝ h (magGeodesicFlow2D hM hKLip t p)
        (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip t p)) =
      magVfX μ lam (fun q => h (magGeodesicFlow2D hM hKLip t q)) p := fun t p => by
    let ψ : R3 → ℝ := fun q => h (magGeodesicFlow2D hM hKLip t q)
    have hψ_cd : ContDiff ℝ 1 ψ :=
      hh.comp (hflow_cd1.comp (contDiff_id.prodMk contDiff_const))
    have h1 : HasDerivAt (fun s => h (magGeodesicFlow2D hM hKLip (t + s) p))
        (fderiv ℝ h (magGeodesicFlow2D hM hKLip t p)
          (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip t p))) 0 := by
      have ha : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      have ht0 : t + (0 : ℝ) = t := add_zero t
      have hcomp := (ht0 ▸ hpt_deriv t p).comp 0 ha
      simpa [Function.comp_def, add_zero, mul_one] using hcomp
    have h2 : HasDerivAt (fun s => ψ (magGeodesicFlow2D hM hKLip s p)) (magVfX μ lam ψ p) 0 := by
      have hfd := (hψ_cd.differentiable (by norm_num) (magGeodesicFlow2D hM hKLip 0 p)).hasFDerivAt
      have hc : HasDerivAt (fun s => ψ (magGeodesicFlow2D hM hKLip s p))
          ((fderiv ℝ ψ (magGeodesicFlow2D hM hKLip 0 p))
            (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip 0 p))) 0 :=
        hfd.comp_hasDerivAt 0 (odeGlobalFlow_hasDerivAt hM hKLip p 0)
      refine hc.congr_deriv ?_
      change fderiv ℝ ψ (odeGlobalFlow hM hKLip 0 p)
        (magGeodesicVecField μ lam (odeGlobalFlow hM hKLip 0 p)) = magVfX μ lam ψ p
      rw [odeGlobalFlow_zero, fderiv_magGeodesicVecField_eq_magVfX]
    have hsemi : (fun s => h (magGeodesicFlow2D hM hKLip (t + s) p)) =
        fun s => ψ (magGeodesicFlow2D hM hKLip s p) :=
      funext fun s => by dsimp only [ψ, magGeodesicFlow2D]; rw [odeGlobalFlow_add]
    rw [hsemi] at h1
    exact h1.unique h2
  let Φ : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y θ =>
    h (magGeodesicFlow2D hM hKLip t (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun t x y θ =>
    fderiv ℝ h (magGeodesicFlow2D hM hKLip t (mk3 x y θ))
      (magGeodesicVecField μ lam (magGeodesicFlow2D hM hKLip t (mk3 x y θ))) *
      Real.exp (2 * μ (mk2 x y))
  have hΦ_joint : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => Φ z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    have hfl : Continuous (fun z : ℝ × ℝ × ℝ × ℝ =>
        magGeodesicFlow2D hM hKLip z.1 (mk3 z.2.1 z.2.2.1 z.2.2.2)) :=
      (odeGlobalFlow_continuous hM hKLip).comp
        ((continuous_mk3_mag.comp continuous_snd).prodMk continuous_fst)
    have h2 : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => Real.exp (2 * μ (mk2 z.2.1 z.2.2.1))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hμ.continuous.comp (continuous_mk2_mag.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
    exact (hh.continuous.comp hfl).mul h2
  have hG_joint : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    have hfl : Continuous (fun z : ℝ × ℝ × ℝ × ℝ =>
        magGeodesicFlow2D hM hKLip z.1 (mk3 z.2.1 z.2.2.1 z.2.2.2)) :=
      (odeGlobalFlow_continuous hM hKLip).comp
        ((continuous_mk3_mag.comp continuous_snd).prodMk continuous_fst)
    have hfd_h : Continuous (fderiv ℝ h) :=
      (hh.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuous
    have h1 := isBoundedBilinearMap_apply.continuous.comp
      ((hfd_h.comp hfl).prodMk (hKLip.continuous.comp hfl))
    have h2 : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => Real.exp (2 * μ (mk2 z.2.1 z.2.2.1))) :=
      Real.continuous_exp.comp (continuous_const.mul
        (hμ.continuous.comp (continuous_mk2_mag.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
    exact h1.mul h2
  let Iθ : ℝ → ℝ → ℝ → ℝ := fun t x y => ∫ θ in (-Real.pi)..Real.pi, Φ t x y θ
  let Iθ' : ℝ → ℝ → ℝ → ℝ := fun t x y => ∫ θ in (-Real.pi)..Real.pi, G t x y θ
  have hIθ_c : Continuous (fun p : (ℝ × ℝ) × ℝ => Iθ p.1.1 p.1.2 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (θ : ℝ) => Φ p.1.1 p.1.2 p.2 θ)
      (by
        change Continuous ((fun z : ℝ × ℝ × ℝ × ℝ => Φ z.1 z.2.1 z.2.2.1 z.2.2.2) ∘
          fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1.1, p.1.1.2, p.1.2, p.2))
        exact hΦ_joint.comp (by fun_prop)) (-Real.pi) Real.pi
  have hIθ'_c : Continuous (fun p : (ℝ × ℝ) × ℝ => Iθ' p.1.1 p.1.2 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (θ : ℝ) => G p.1.1 p.1.2 p.2 θ)
      (by
        change Continuous ((fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2.1 z.2.2.1 z.2.2.2) ∘
          fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.1.1, p.1.1.2, p.1.2, p.2))
        exact hG_joint.comp (by fun_prop)) (-Real.pi) Real.pi
  let Iy : ℝ → ℝ → ℝ := fun t x => ∫ y in (-R / 2)..(R / 2), Iθ t x y
  let Iy' : ℝ → ℝ → ℝ := fun t x => ∫ y in (-R / 2)..(R / 2), Iθ' t x y
  have hIy_c : Continuous (fun p : ℝ × ℝ => Iy p.1 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIθ_c (-R / 2) (R / 2)
  have hIy'_c : Continuous (fun p : ℝ × ℝ => Iy' p.1 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIθ'_c (-R / 2) (R / 2)
  have hd_Iθ : ∀ s x y, HasDerivAt (fun τ => Iθ τ x y) (Iθ' s x y) s := fun s x y =>
    hasDerivAt_int_joint_mag
      (hΦ_joint.comp (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_snd))))
      (hG_joint.comp (continuous_fst.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_snd))))
      (fun τ θ => (hpt_deriv τ (mk3 x y θ)).mul_const _)
  have hd_Iy : ∀ s x, HasDerivAt (fun τ => Iy τ x) (Iy' s x) s := fun s x =>
    hasDerivAt_int_joint_mag
      (hIθ_c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      (hIθ'_c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      (fun τ y => hd_Iθ τ x y)
  let F : ℝ → ℝ := fun t => ∫ x in (-R / 2)..(R / 2), Iy t x
  have hF_deriv : ∀ t ∈ Set.Icc (-T) T, HasDerivAt F 0 t := fun t ht => by
    have hdx := hasDerivAt_int_joint_mag (a := -R / 2) (b := R / 2) hIy_c hIy'_c hd_Iy (t₀ := t)
    refine hdx.congr_deriv ?_
    have hrew : (∫ x in (-R / 2)..(R / 2), Iy' t x) =
        ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
          magVfX μ lam (fun q => h (magGeodesicFlow2D hM hKLip t q)) (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y)) :=
      intervalIntegral.integral_congr fun x _ =>
        intervalIntegral.integral_congr fun y _ =>
          intervalIntegral.integral_congr fun θ _ => by
            dsimp only [G]; rw [hpt_eq_magVfX t (mk3 x y θ)]
    rw [hrew]
    have hψ_cd : ContDiff ℝ 1 (fun q => h (magGeodesicFlow2D hM hKLip t q)) :=
      hh.comp (hflow_cd1.comp (contDiff_id.prodMk contDiff_const))
    have hψ_per : ∀ x y θ,
        h (magGeodesicFlow2D hM hKLip t (mk3 x y (θ + 2 * Real.pi))) =
        h (magGeodesicFlow2D hM hKLip t (mk3 x y θ)) := fun x y θ => by
      have hmk : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
        ext j; fin_cases j <;> simp [mk3]
      rw [hmk, magGeodesicFlow2D, odeGlobalFlow_add_const hM hKLip
        (magGeodesicVecField_periodic μ lam) t]
      set q := odeGlobalFlow hM hKLip t (mk3 x y θ)
      have hq : q + mk3 0 0 (2 * Real.pi) = mk3 (q 0) (q 1) (q 2 + 2 * Real.pi) := by
        ext j; fin_cases j <;> simp [mk3]
      have hq0 : mk3 (q 0) (q 1) (q 2) = q := by ext j; fin_cases j <;> rfl
      rw [hq, hper, hq0]; rfl
    rw [magLiouville_divergence_flux_2D R hμ hlam hψ_cd hψ_per]
    have hbdry_zero : ∀ p : R3, (|p 0| = R / 2 ∨ |p 1| = R / 2) →
        h (magGeodesicFlow2D hM hKLip t p) = 0 := fun p hp => by
      apply hsupp
      have hdisp := magFlow_displacement_le hM hKLip p t
      have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
      have hMT : ‖magGeodesicFlow2D hM hKLip t p - p‖ ≤ (M : ℝ) * T :=
        hdisp.trans (mul_le_mul_of_nonneg_left ht_abs (NNReal.coe_nonneg M))
      have h0 : |(magGeodesicFlow2D hM hKLip t p) 0 - p 0| ≤ (M : ℝ) * T :=
        (PiLp.norm_apply_le (magGeodesicFlow2D hM hKLip t p - p) 0).trans hMT
      have h1 : |(magGeodesicFlow2D hM hKLip t p) 1 - p 1| ≤ (M : ℝ) * T :=
        (PiLp.norm_apply_le (magGeodesicFlow2D hM hKLip t p - p) 1).trans hMT
      rcases hp with hpx | hpy
      · intro ⟨hl0, _⟩
        have htri : |p 0| - |(magGeodesicFlow2D hM hKLip t p) 0| ≤
            |(magGeodesicFlow2D hM hKLip t p) 0 - p 0| := by
          have := abs_sub_abs_le_abs_sub (p 0) ((magGeodesicFlow2D hM hKLip t p) 0)
          rwa [abs_sub_comm] at this
        dsimp only [R] at hpx; linarith
      · intro ⟨_, hl1⟩
        have htri : |p 1| - |(magGeodesicFlow2D hM hKLip t p) 1| ≤
            |(magGeodesicFlow2D hM hKLip t p) 1 - p 1| := by
          have := abs_sub_abs_le_abs_sub (p 1) ((magGeodesicFlow2D hM hKLip t p) 1)
          rwa [abs_sub_comm] at this
        dsimp only [R] at hpy; linarith
    have habs_pos : |R / 2| = R / 2 := abs_of_pos (half_pos hR_pos)
    have habs_neg : |-R / 2| = R / 2 := by rw [neg_div, abs_neg, habs_pos]
    exact magBdryFlux_eq_zero
      (fun y θ => ⟨hbdry_zero _ (Or.inl (by change |R / 2| = R / 2; exact habs_pos)),
        hbdry_zero _ (Or.inl (by change |-R / 2| = R / 2; exact habs_neg))⟩)
      (fun x θ => ⟨hbdry_zero _ (Or.inr (by change |R / 2| = R / 2; exact habs_pos)),
        hbdry_zero _ (Or.inr (by change |-R / 2| = R / 2; exact habs_neg))⟩)
  intro t ht
  have hF_const : F t = F 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := F) (f' := fun _ => (0 : ℝ))
      (fun s hs => hF_deriv s (Set.uIcc_subset_Icc ⟨by linarith, hT.le⟩ ht hs))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hF0 : F 0 = ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
      ∫ θ in (-Real.pi)..Real.pi, h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := by
    have h0_eq : ∀ x y θ, Φ 0 x y θ = h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun x y θ => by
      dsimp only [Φ, magGeodesicFlow2D]; rw [odeGlobalFlow_zero]
    have hLR : L / 2 ≤ R / 2 := by dsimp only [R]; linarith [mul_nonneg (NNReal.coe_nonneg M) hT.le]
    have hF0_x : F 0 = ∫ x in (-L / 2)..(L / 2), Iy 0 x := by
      refine integral_Icc_eq_enlarged_mag (by linarith) (by linarith) hLR
        (hIy_c.comp (continuous_const.prodMk continuous_id)) fun x hx => ?_
      dsimp only [Iy, Iθ]
      refine (intervalIntegral.integral_congr fun y _ =>
        (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero).trans
          intervalIntegral.integral_zero
      have h0_out : ¬ (|(mk3 x y θ) 0| < L / 2 ∧ |(mk3 x y θ) 1| < L / 2) := fun ⟨h0, _⟩ => by
        have h0' : |x| < L / 2 := by simpa [mk3] using h0
        have habs := abs_lt.mp h0'
        exact hx ⟨by linarith [habs.1], habs.2⟩
      rw [h0_eq, hsupp (mk3 x y θ) h0_out, zero_mul]
    rw [hF0_x]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hIy0_y : Iy 0 x = ∫ y in (-L / 2)..(L / 2), Iθ 0 x y := by
      refine integral_Icc_eq_enlarged_mag (by linarith) (by linarith) hLR
        (hIθ_c.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
        fun y hy => ?_
      dsimp only [Iθ]
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
      have h1_out : ¬ (|(mk3 x y θ) 0| < L / 2 ∧ |(mk3 x y θ) 1| < L / 2) := fun ⟨_, h1⟩ => by
        have h1' : |y| < L / 2 := by simpa [mk3] using h1
        have habs := abs_lt.mp h1'
        exact hy ⟨by linarith [habs.1], habs.2⟩
      rw [h0_eq, hsupp (mk3 x y θ) h1_out, zero_mul]
    rw [hIy0_y]
    exact intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => h0_eq x y θ
  exact hF_const.trans hF0

private lemma intervalIntegral_swap_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuous_parametric_intervalIntegral_two {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (fun p : X × ℝ => f p.1 p.2))
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ t in (a x)..(b x), f x t) := by
  have heq : (fun x => ∫ t in (a x)..(b x), f x t) =
      fun x => (∫ t in (0 : ℝ)..(b x), f x t) - (∫ t in (0 : ℝ)..(a x), f x t) := funext fun x => by
    have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hfx.intervalIntegrable 0 (a x)) (hfx.intervalIntegrable (a x) (b x))
    linarith
  rw [heq]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hf hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0) hf ha)

private lemma box3_integral_mono {L : ℝ} (hL : 0 < L) {F G : ℝ → ℝ → ℝ → ℝ}
    (hF_c : Continuous (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2))
    (hG_c : Continuous (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2))
    (hle : ∀ x y θ, |x| ≤ L / 2 → |y| ≤ L / 2 → F x y θ ≤ G x y θ) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ) ≤
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G x y θ := by
  have hFy : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ : ℝ) => F p.1 p.2 θ) hF_c (-Real.pi) Real.pi
  have hGy : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, G p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ : ℝ) => G p.1 p.2 θ) hG_c (-Real.pi) Real.pi
  have hFx : Continuous (fun x : ℝ =>
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, F x y θ) hFy (-L / 2) (L / 2)
  have hGx : Continuous (fun x : ℝ =>
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, G x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, G x y θ) hGy (-L / 2) (L / 2)
  refine intervalIntegral.integral_mono_on (by linarith)
    (hFx.intervalIntegrable _ _) (hGx.intervalIntegrable _ _) fun x hx => ?_
  refine intervalIntegral.integral_mono_on (by linarith)
    ((hFy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hGy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun y hy => ?_
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hF_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
    ((hG_c.comp ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _)
    fun θ _ => hle x y θ (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
      (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)

private lemma box3_integral_fubini_enlarge {L R T : ℝ} (hL : 0 < L) (hLR : L / 2 ≤ R / 2)
    (hT : 0 < T) {Ψ : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hΨ_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hΨ_nn : ∀ s x y θ, 0 ≤ Ψ s x y θ) :
    (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
      ∫ s in (0 : ℝ)..T, Ψ s x y θ) ≤
    ∫ s in (0 : ℝ)..T, ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2),
      ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ := by
  have hRHS_s_c : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Ψ p.2 p.1.1.1 p.1.1.2 p.1.2) := by
    change Continuous ((fun z : ℝ × ℝ × ℝ × ℝ => Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) ∘
      fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.2, p.1.1.1, p.1.1.2, p.1.2))
    exact hΨ_c.comp (by fun_prop)
  have hRHS_θ_c : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ s in (0 : ℝ)..T, Ψ s p.1.1 p.1.2 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (s : ℝ) => Ψ s p.1.1 p.1.2 p.2) hRHS_s_c 0 T
  have hRHS_y_c : Continuous (fun p : ℝ × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ : ℝ) => ∫ s in (0 : ℝ)..T, Ψ s p.1 p.2 θ)
      hRHS_θ_c (-Real.pi) Real.pi
  have hsub_nn : ∀ a b A B : ℝ, A ≤ a → a ≤ b → b ≤ B → ∀ g : ℝ → ℝ, Continuous g →
      (∀ t, 0 ≤ g t) → ∫ t in a..b, g t ≤ ∫ t in A..B, g t :=
    fun a b A B hAa hab hbB g hg hgnn => by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable A a) (hg.intervalIntegrable a b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable A b) (hg.intervalIntegrable b B)
      have hLnn : 0 ≤ ∫ t in A..a, g t := intervalIntegral.integral_nonneg hAa fun _ _ => hgnn _
      have hRnn : 0 ≤ ∫ t in b..B, g t := intervalIntegral.integral_nonneg hbB fun _ _ => hgnn _
      linarith
  have hinner_nn : ∀ x y, 0 ≤ ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ :=
    fun x y => intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
      intervalIntegral.integral_nonneg hT.le fun s _ => hΨ_nn s x y θ
  have hL_x_c : Continuous (fun x : ℝ =>
      ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ)
      hRHS_y_c (-L / 2) (L / 2)
  have hR_x_c : Continuous (fun x : ℝ =>
      ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ)
      hRHS_y_c (-R / 2) (R / 2)
  have hstep_y :
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        ∫ s in (0 : ℝ)..T, Ψ s x y θ) ≤
      ∫ x in (-L / 2)..(L / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
        ∫ s in (0 : ℝ)..T, Ψ s x y θ :=
    intervalIntegral.integral_mono_on (by linarith)
      (hL_x_c.intervalIntegrable _ _) (hR_x_c.intervalIntegrable _ _) fun x _ =>
      hsub_nn (-L / 2) (L / 2) (-R / 2) (R / 2) (by linarith) (by linarith) hLR
        (fun y => ∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ)
        (hRHS_y_c.comp (continuous_const.prodMk continuous_id)) (hinner_nn x)
  have hstep_x :
      (∫ x in (-L / 2)..(L / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
        ∫ s in (0 : ℝ)..T, Ψ s x y θ) ≤
      ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
        ∫ s in (0 : ℝ)..T, Ψ s x y θ :=
    hsub_nn (-L / 2) (L / 2) (-R / 2) (R / 2) (by linarith) (by linarith) hLR _ hR_x_c
      (fun x => intervalIntegral.integral_nonneg (by linarith) fun y _ => hinner_nn x y)
  have hswap1 : ∀ x y,
      (∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..T, Ψ s x y θ) =
      ∫ s in (0 : ℝ)..T, ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ := fun x y =>
    intervalIntegral_swap_of_le (by linarith [Real.pi_pos]) hT.le
      (hΨ_c.comp (continuous_snd.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_fst))))
  have hΨθ_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∫ θ in (-Real.pi)..Real.pi, Ψ p.2 p.1.1 p.1.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (θ : ℝ) => Ψ p.2 p.1.1 p.1.2 θ)
      (by
        change Continuous ((fun z : ℝ × ℝ × ℝ × ℝ => Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) ∘
          fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.2, p.1.1.1, p.1.1.2, p.2))
        exact hΨ_c.comp (by fun_prop))
      (-Real.pi) Real.pi
  have hswap2 : ∀ x,
      (∫ y in (-R / 2)..(R / 2), ∫ s in (0 : ℝ)..T, ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ) =
      ∫ s in (0 : ℝ)..T, ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ :=
    fun x => intervalIntegral_swap_of_le (by linarith) hT.le
      (hΨθ_c.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  have hΨy_c : Continuous (fun p : ℝ × ℝ =>
      ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, Ψ p.2 p.1 y θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, Ψ p.2 p.1 y θ)
      (hΨθ_c.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))) (-R / 2) (R / 2)
  have hswap3 :
      (∫ x in (-R / 2)..(R / 2), ∫ s in (0 : ℝ)..T,
        ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ) =
      ∫ s in (0 : ℝ)..T, ∫ x in (-R / 2)..(R / 2),
        ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ :=
    intervalIntegral_swap_of_le (by linarith) hT.le hΨy_c
  refine (hstep_y.trans hstep_x).trans_eq ?_
  simp_rw [hswap1, hswap2]
  exact hswap3

private lemma box3_integral_continuous {F : ℝ → ℝ → ℝ → ℝ}
    (hF_c : Continuous (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.1.2 p.2)) :
    Continuous (fun L' : ℝ =>
      ∫ x in (-L' / 2)..(L' / 2), ∫ y in (-L' / 2)..(L' / 2),
        ∫ θ in (-Real.pi)..Real.pi, F x y θ) := by
  have hIθ_c : Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi, F p.1 p.2 θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ : ℝ) => F p.1 p.2 θ) hF_c (-Real.pi) Real.pi
  have hIy_c : Continuous (fun p : ℝ × ℝ =>
      ∫ y in (-p.1 / 2)..(p.1 / 2), ∫ θ in (-Real.pi)..Real.pi, F p.2 y θ) :=
    continuous_parametric_intervalIntegral_two
      (f := fun (p : ℝ × ℝ) (y : ℝ) => ∫ θ in (-Real.pi)..Real.pi, F p.2 y θ)
      (hIθ_c.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      ((continuous_fst.neg).div_const 2) (continuous_fst.div_const 2)
  exact continuous_parametric_intervalIntegral_two
    (f := fun (L' : ℝ) (x : ℝ) =>
      ∫ y in (-L' / 2)..(L' / 2), ∫ θ in (-Real.pi)..Real.pi, F x y θ)
    hIy_c ((continuous_id.neg).div_const 2) (continuous_id.div_const 2)

/-- **Universal Curved Magnetic Geodesic Poincaré Inequality (ZERO Curvature Sign Needed!):**
For ANY `L > 0`, `T > 0`, `C²` conformal exponent `μ`, continuous magnetic field `λ`, smooth
bounded magnetic vector field `magGeodesicVecField μ lam` with uniform magnetic escape time `T`,
and ANY `C²` Pestov-admissible `v : R3 → ℝ` (`IsPestovAdmissible L v`):
`smNormSq L μ v ≤ T ^ 2 * smNormSq L μ (magVfX μ lam v)`! -/
theorem curved_mag_geodesic_poincare_2D {L T : ℝ} (hL : 0 < L)
    {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 2 μ) (hlam : Continuous lam) {M K : ℝ≥0}
    (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hW_c1 : IsBoundedContDiff 1 (magGeodesicVecField μ lam))
    (hesc : HasUniformMagEscapeTime L T hM hKLip)
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) (hadm : IsPestovAdmissible L v) :
    smNormSq L μ v ≤ T ^ 2 * smNormSq L μ (magVfX μ lam v) := by
  have hT : 0 < T := hesc.1
  have hmagVfX_cd1 : ContDiff ℝ 1 (magVfX μ lam v) := by
    have hv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := (1 : ℕ∞)) (by norm_num)
    have hfun : magVfX μ lam v = fun p => fderiv ℝ v p (magGeodesicVecField μ lam p) :=
      funext fun p => (fderiv_magGeodesicVecField_eq_magVfX p).symm
    rw [hfun]
    exact isBoundedBilinearMap_apply.contDiff.comp (hv1.prodMk hW_c1.1)
  have hv_per : ∀ p : R3, v (p + mk3 0 0 (2 * Real.pi)) = v p := fun p => by
    have h1 : p + mk3 0 0 (2 * Real.pi) = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    have h2 : mk3 (p 0) (p 1) (p 2) = p := by ext j; fin_cases j <;> rfl
    rw [h1, hadm.1, h2]
  have hmagVfX_per : ∀ x y θ,
      magVfX μ lam v (mk3 x y (θ + 2 * Real.pi)) = magVfX μ lam v (mk3 x y θ) := by
    intro x y θ
    have hmk : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    rw [hmk, ← fderiv_magGeodesicVecField_eq_magVfX, ← fderiv_magGeodesicVecField_eq_magVfX,
      magGeodesicVecField_periodic]
    have hfd : fderiv ℝ v (mk3 x y θ + mk3 0 0 (2 * Real.pi)) = fderiv ℝ v (mk3 x y θ) := by
      have h1 := ((hv.differentiable (by norm_num)
        (mk3 x y θ + mk3 0 0 (2 * Real.pi))).hasFDerivAt.comp (mk3 x y θ)
        ((hasFDerivAt_id (mk3 x y θ)).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
      have hcomp : v ∘ (fun z : R3 => id z + mk3 0 0 (2 * Real.pi)) = v := funext hv_per
      rw [hcomp] at h1
      simpa using h1.symm
    rw [hfd]
  have hexit : ∀ p : R3, |p 0| ≤ L / 2 → |p 1| ≤ L / 2 →
      ∃ τ ∈ Set.Icc (0 : ℝ) T,
        v (magGeodesicFlow2D hM hKLip τ p) = 0 ∧
        ∀ s ∈ Set.Icc (0 : ℝ) τ,
          |(magGeodesicFlow2D hM hKLip s p) 0| ≤ L / 2 ∧
          |(magGeodesicFlow2D hM hKLip s p) 1| ≤ L / 2 := by
    intro p hp0 hp1
    by_cases hbd : |p 0| = L / 2 ∨ |p 1| = L / 2
    · refine ⟨0, ⟨le_rfl, hT.le⟩, ?_, fun s hs => ?_⟩
      · rw [magGeodesicFlow2D, odeGlobalFlow_zero]
        have hp_mk : p = mk3 (p 0) (p 1) (p 2) := by ext j; fin_cases j <;> rfl
        rw [hp_mk]
        rcases hbd with h0 | h1
        · rcases eq_or_eq_neg_of_abs_eq h0 with h0p | h0n
          · rw [h0p]; exact (hadm.2.1 (p 1) (p 2)).1
          · rw [h0n, ← neg_div]; exact (hadm.2.1 (p 1) (p 2)).2
        · rcases eq_or_eq_neg_of_abs_eq h1 with h1p | h1n
          · rw [h1p]; exact (hadm.2.2 (p 0) (p 2)).1
          · rw [h1n, ← neg_div]; exact (hadm.2.2 (p 0) (p 2)).2
      · have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0, magGeodesicFlow2D, odeGlobalFlow_zero]
        exact ⟨hp0, hp1⟩
    · push Not at hbd
      have hp0_lt : |p 0| < L / 2 := lt_of_le_of_ne hp0 hbd.1
      have hp1_lt : |p 1| < L / 2 := lt_of_le_of_ne hp1 hbd.2
      let γ : ℝ → R3 := fun s => magGeodesicFlow2D hM hKLip s p
      have hγc : Continuous γ :=
        (odeGlobalFlow_continuous hM hKLip).comp (continuous_const.prodMk continuous_id)
      let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) T | L / 2 ≤ |(γ s) 0| ∨ L / 2 ≤ |(γ s) 1|}
      have hS_closed : IsClosed S := isClosed_Icc.inter
        ((isClosed_le continuous_const (continuous_abs.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hγc))).union
         (isClosed_le continuous_const (continuous_abs.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hγc))))
      have hT_mem : T ∈ S := by
        refine ⟨⟨hT.le, le_rfl⟩, ?_⟩
        have hnot := hesc.2 p (by linarith) (by linarith) T (by rw [abs_of_pos hT])
        rw [not_and_or, not_lt, not_lt] at hnot
        exact hnot
      have hS_ne : S.Nonempty := ⟨T, hT_mem⟩
      have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      set τ : ℝ := sInf S
      have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hτ_pos : 0 < τ := by
        refine lt_of_le_of_ne hτ_mem.1.1 ?_
        intro h0
        have h0_mem : (0 : ℝ) ∈ S := h0 ▸ hτ_mem
        rcases h0_mem.2 with h0x | h0y
        · rw [show γ 0 = p from odeGlobalFlow_zero hM hKLip p] at h0x; linarith
        · rw [show γ 0 = p from odeGlobalFlow_zero hM hKLip p] at h0y; linarith
      have hlt_in : ∀ s ∈ Set.Ico (0 : ℝ) τ, |(γ s) 0| < L / 2 ∧ |(γ s) 1| < L / 2 := fun s hs => by
        by_contra hnot
        rw [not_and_or, not_lt, not_lt] at hnot
        have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hnot⟩
        exact not_le_of_gt hs.2 (csInf_le hS_bdd hsS)
      have hτ_le : |(γ τ) 0| ≤ L / 2 ∧ |(γ τ) 1| ≤ L / 2 := by
        have hseq : ∀ n : ℕ, |(γ (τ - τ / (n + 2 : ℝ))) 0| ≤ L / 2 ∧
            |(γ (τ - τ / (n + 2 : ℝ))) 1| ≤ L / 2 := fun n => by
          have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
          have hdiv_pos : 0 < τ / (n + 2 : ℝ) := div_pos hτ_pos hpos2
          have hdiv_lt : τ / (n + 2 : ℝ) < τ := by rw [div_lt_iff₀ hpos2]; nlinarith
          have hin := hlt_in (τ - τ / (n + 2 : ℝ)) ⟨by linarith, by linarith⟩
          exact ⟨hin.1.le, hin.2.le⟩
        have htend : Tendsto (fun n : ℕ => τ - τ / (n + 2 : ℝ)) atTop (𝓝 τ) := by
          have h0 : Tendsto (fun n : ℕ => τ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        have h0c : Continuous (fun s => |(γ s) 0|) :=
          continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hγc)
        have h1c : Continuous (fun s => |(γ s) 1|) :=
          continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hγc)
        exact ⟨le_of_tendsto (h0c.continuousAt.tendsto.comp htend)
            (Eventually.of_forall fun n => (hseq n).1),
          le_of_tendsto (h1c.continuousAt.tendsto.comp htend)
            (Eventually.of_forall fun n => (hseq n).2)⟩
      refine ⟨τ, hτ_mem.1, ?_, fun s hs => ?_⟩
      · have hγ_mk : γ τ = mk3 ((γ τ) 0) ((γ τ) 1) ((γ τ) 2) := by ext j; fin_cases j <;> rfl
        rw [show magGeodesicFlow2D hM hKLip τ p = γ τ from rfl, hγ_mk]
        rcases hτ_mem.2 with h0ge | h1ge
        · have h0eq : |(γ τ) 0| = L / 2 := le_antisymm hτ_le.1 h0ge
          rcases eq_or_eq_neg_of_abs_eq h0eq with h0p | h0n
          · rw [h0p]; exact (hadm.2.1 ((γ τ) 1) ((γ τ) 2)).1
          · rw [h0n, ← neg_div]; exact (hadm.2.1 ((γ τ) 1) ((γ τ) 2)).2
        · have h1eq : |(γ τ) 1| = L / 2 := le_antisymm hτ_le.2 h1ge
          rcases eq_or_eq_neg_of_abs_eq h1eq with h1p | h1n
          · rw [h1p]; exact (hadm.2.2 ((γ τ) 0) ((γ τ) 2)).1
          · rw [h1n, ← neg_div]; exact (hadm.2.2 ((γ τ) 0) ((γ τ) 2)).2
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact hτ_le
        · exact ⟨(hlt_in s ⟨hs.1, hlt⟩).1.le, (hlt_in s ⟨hs.1, hlt⟩).2.le⟩
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      smNormSq L μ v ≤ T ^ 2 * smNormSq (L + 2 * ε) μ (magVfX μ lam v) := by
    intro ε hε
    let b : ContDiffBump (0 : ℝ) := ⟨L / 2, L / 2 + ε, half_pos hL, by linarith⟩
    let h_ε : R3 → ℝ := fun p => b (p 0) * b (p 1) * (magVfX μ lam v p) ^ 2
    have hh_cd1 : ContDiff ℝ 1 h_ε := by
      have hb0 : ContDiff ℝ 1 (fun p : R3 => b (p 0)) :=
        ((b.contDiff (n := (1 : ℕ))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
      have hb1 : ContDiff ℝ 1 (fun p : R3 => b (p 1)) :=
        ((b.contDiff (n := (1 : ℕ))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
      exact (hb0.mul hb1).mul (hmagVfX_cd1.pow 2)
    have hh_nn : ∀ p : R3, 0 ≤ h_ε p := fun p =>
      mul_nonneg (mul_nonneg b.nonneg b.nonneg) (sq_nonneg _)
    have hh_per : ∀ x y θ, h_ε (mk3 x y (θ + 2 * Real.pi)) = h_ε (mk3 x y θ) := fun x y θ => by
      dsimp only [h_ε]
      have h0 : mk3 x y (θ + 2 * Real.pi) 0 = mk3 x y θ 0 := by simp [mk3]
      have h1 : mk3 x y (θ + 2 * Real.pi) 1 = mk3 x y θ 1 := by simp [mk3]
      rw [h0, h1, hmagVfX_per]
    have hh_supp : ∀ p : R3, ¬ (|p 0| < (L + 2 * ε) / 2 ∧ |p 1| < (L + 2 * ε) / 2) →
        h_ε p = 0 := fun p hp => by
      rw [not_and_or, not_lt, not_lt] at hp
      dsimp only [h_ε]
      rcases hp with h0 | h1
      · have hb0 : b (p 0) = 0 := b.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; change L / 2 + ε ≤ |p 0|; linarith)
        rw [hb0, zero_mul, zero_mul]
      · have hb1 : b (p 1) = 0 := b.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; change L / 2 + ε ≤ |p 1|; linarith)
        rw [hb1, mul_zero, zero_mul]
    have hh_le_sq : ∀ p : R3, h_ε p ≤ (magVfX μ lam v p) ^ 2 := fun p => by
      have hb_le : b (p 0) * b (p 1) ≤ 1 := by
        calc b (p 0) * b (p 1) ≤ 1 * 1 := mul_le_mul b.le_one b.le_one b.nonneg zero_le_one
          _ = 1 := one_mul 1
      calc h_ε p = (b (p 0) * b (p 1)) * (magVfX μ lam v p) ^ 2 := rfl
        _ ≤ 1 * (magVfX μ lam v p) ^ 2 := mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)
        _ = (magVfX μ lam v p) ^ 2 := one_mul _
    have hpt_cs : ∀ p : R3, |p 0| ≤ L / 2 → |p 1| ≤ L / 2 →
        v p * v p ≤ T * ∫ s in (0 : ℝ)..T, h_ε (magGeodesicFlow2D hM hKLip s p) := by
      intro p hp0 hp1
      obtain ⟨τ, hτ_mem, hvτ, hτ_in⟩ := hexit p hp0 hp1
      have hflow_c : Continuous (fun s => magGeodesicFlow2D hM hKLip s p) :=
        (odeGlobalFlow_continuous hM hKLip).comp (continuous_const.prodMk continuous_id)
      have hderiv_v : ∀ s, HasDerivAt (fun τ => v (magGeodesicFlow2D hM hKLip τ p))
          (magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) s := fun s => by
        have hfd := (hv.differentiable (by norm_num) (magGeodesicFlow2D hM hKLip s p)).hasFDerivAt
        refine (hfd.comp_hasDerivAt s (odeGlobalFlow_hasDerivAt hM hKLip p s)).congr_deriv ?_
        exact fderiv_magGeodesicVecField_eq_magVfX _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := τ)
        (fun s _ => hderiv_v s) ((hmagVfX_cd1.continuous.comp hflow_c).intervalIntegrable 0 τ)
      rw [hvτ, magGeodesicFlow2D, odeGlobalFlow_zero, zero_sub] at hftc
      have hv_eq : v p = -(∫ s in (0 : ℝ)..τ, magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) := by
        linarith
      set I1 : ℝ := ∫ s in (0 : ℝ)..τ, magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)
      set I2 : ℝ := ∫ s in (0 : ℝ)..τ, (magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) ^ 2
      have hcs : I1 ^ 2 ≤ τ * I2 := by
        by_cases hτ0 : τ = 0
        · simp [I1, I2, hτ0]
        · have hτp : 0 < τ := lt_of_le_of_ne hτ_mem.1 (Ne.symm hτ0)
          have hnn : 0 ≤ ∫ s in (0 : ℝ)..τ,
              (τ * magVfX μ lam v (magGeodesicFlow2D hM hKLip s p) - I1) ^ 2 :=
            intervalIntegral.integral_nonneg hτ_mem.1 fun s _ => sq_nonneg _
          have hexp : ∀ s, (τ * magVfX μ lam v (magGeodesicFlow2D hM hKLip s p) - I1) ^ 2 =
              τ ^ 2 * (magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) ^ 2 -
              (2 * τ * I1) * magVfX μ lam v (magGeodesicFlow2D hM hKLip s p) + I1 ^ 2 :=
            fun _ => by ring
          simp_rw [hexp] at hnn
          have hc1 : Continuous (fun s => magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) :=
            hmagVfX_cd1.continuous.comp hflow_c
          have hc2 : Continuous (fun s => (magVfX μ lam v (magGeodesicFlow2D hM hKLip s p)) ^ 2) :=
            hc1.pow 2
          rw [intervalIntegral.integral_add
              (((hc2.const_mul _).intervalIntegrable 0 τ).sub
                ((hc1.const_mul _).intervalIntegrable 0 τ))
              intervalIntegrable_const,
            intervalIntegral.integral_sub
              ((hc2.const_mul _).intervalIntegrable 0 τ)
              ((hc1.const_mul _).intervalIntegrable 0 τ),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnn
          have hfac : τ * (τ * I2 - I1 ^ 2) = τ ^ 2 * I2 - 2 * τ * I1 * I1 + τ * I1 ^ 2 := by
            ring
          nlinarith
      have hI2_le_h : I2 ≤ ∫ s in (0 : ℝ)..τ, h_ε (magGeodesicFlow2D hM hKLip s p) := by
        refine intervalIntegral.integral_mono_on hτ_mem.1
          (((hmagVfX_cd1.continuous.comp hflow_c).pow 2).intervalIntegrable 0 τ)
          ((hh_cd1.continuous.comp hflow_c).intervalIntegrable 0 τ) fun s hs => ?_
        have hin := hτ_in s hs
        have hb0 : b ((magGeodesicFlow2D hM hKLip s p) 0) = 1 :=
          b.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hin.1)
        have hb1 : b ((magGeodesicFlow2D hM hKLip s p) 1) = 1 :=
          b.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hin.2)
        dsimp only [h_ε]; rw [hb0, hb1, one_mul, one_mul]
      have hτ_to_T : ∫ s in (0 : ℝ)..τ, h_ε (magGeodesicFlow2D hM hKLip s p) ≤
          ∫ s in (0 : ℝ)..T, h_ε (magGeodesicFlow2D hM hKLip s p) := by
        have hadd : (∫ s in (0 : ℝ)..τ, h_ε (magGeodesicFlow2D hM hKLip s p)) +
            (∫ s in τ..T, h_ε (magGeodesicFlow2D hM hKLip s p)) =
            ∫ s in (0 : ℝ)..T, h_ε (magGeodesicFlow2D hM hKLip s p) :=
          intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hh_cd1.continuous.comp hflow_c).intervalIntegrable 0 τ)
            ((hh_cd1.continuous.comp hflow_c).intervalIntegrable τ T)
        have htail : 0 ≤ ∫ s in τ..T, h_ε (magGeodesicFlow2D hM hKLip s p) :=
          intervalIntegral.integral_nonneg hτ_mem.2 fun s _ => hh_nn _
        linarith
      have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hτ_mem.1 fun _ _ => sq_nonneg _
      have hv_sq : v p * v p = I1 ^ 2 := by rw [hv_eq]; ring
      calc v p * v p = I1 ^ 2 := hv_sq
        _ ≤ τ * I2 := hcs
        _ ≤ T * I2 := mul_le_mul_of_nonneg_right hτ_mem.2 hI2_nn
        _ ≤ T * ∫ s in (0 : ℝ)..T, h_ε (magGeodesicFlow2D hM hKLip s p) :=
            mul_le_mul_of_nonneg_left (hI2_le_h.trans hτ_to_T) hT.le
    set L' : ℝ := L + 2 * ε
    have hL' : 0 < L' := by dsimp only [L']; linarith
    set R : ℝ := 2 * (L' + (M : ℝ) * T + 1)
    have hLR : L / 2 ≤ R / 2 := by
      dsimp only [R, L']; linarith [mul_nonneg (NNReal.coe_nonneg M) hT.le]
    let Ψ : ℝ → ℝ → ℝ → ℝ → ℝ := fun s x y θ =>
      h_ε (magGeodesicFlow2D hM hKLip s (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y))
    have hΨ_c : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) := by
      have hfl : Continuous (fun z : ℝ × ℝ × ℝ × ℝ =>
          magGeodesicFlow2D hM hKLip z.1 (mk3 z.2.1 z.2.2.1 z.2.2.2)) :=
        (odeGlobalFlow_continuous hM hKLip).comp
          ((continuous_mk3_mag.comp continuous_snd).prodMk continuous_fst)
      have h2 : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => Real.exp (2 * μ (mk2 z.2.1 z.2.2.1))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (hμ.continuous.comp (continuous_mk2_mag.comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
      exact (hh_cd1.continuous.comp hfl).mul h2
    have hΨ_nn : ∀ s x y θ, 0 ≤ Ψ s x y θ := fun s x y θ =>
      mul_nonneg (hh_nn _) (Real.exp_pos _).le
    have hmk3_p : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) :=
      continuous_mk3_mag.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hRHS_s_c : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Ψ p.2 p.1.1.1 p.1.1.2 p.1.2) := by
      change Continuous ((fun z : ℝ × ℝ × ℝ × ℝ => Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) ∘
        fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.2, p.1.1.1, p.1.1.2, p.1.2))
      exact hΨ_c.comp (by fun_prop)
    have hRHS_θ_c : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ s in (0 : ℝ)..T, Ψ s p.1.1 p.1.2 p.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : (ℝ × ℝ) × ℝ) (s : ℝ) => Ψ s p.1.1 p.1.2 p.2) hRHS_s_c 0 T
    have hstep1 : smNormSq L μ v ≤
        T * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
          ∫ s in (0 : ℝ)..T, Ψ s x y θ := by
      unfold smNormSq smInner
      have hLHS_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          v (mk3 p.1.1 p.1.2 p.2) * v (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        ((hv.continuous.comp hmk3_p).mul (hv.continuous.comp hmk3_p)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hμ.continuous.comp (continuous_mk2_mag.comp continuous_fst))))
      have hmono := box3_integral_mono hL
        (F := fun x y θ => v (mk3 x y θ) * v (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
        (G := fun x y θ => T * ∫ s in (0 : ℝ)..T, Ψ s x y θ)
        hLHS_c (hRHS_θ_c.const_mul T) fun x y θ hx_abs hy_abs => by
        have hpt := hpt_cs (mk3 x y θ) hx_abs hy_abs
        have hpull : T * ∫ s in (0 : ℝ)..T, Ψ s x y θ =
            (T * ∫ s in (0 : ℝ)..T, h_ε (magGeodesicFlow2D hM hKLip s (mk3 x y θ))) *
              Real.exp (2 * μ (mk2 x y)) := by
          dsimp only [Ψ]; rw [intervalIntegral.integral_mul_const]; ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_right hpt (Real.exp_pos _).le
      simpa only [intervalIntegral.integral_const_mul] using hmono
    have hstep23 := box3_integral_fubini_enlarge hL hLR hT hΨ_c hΨ_nn
    have hliouv := liouville_invariance_magGeodesicFlow_2D hL' hT hμ hlam hM hKLip hW_c1
      hh_cd1 hh_per hh_supp
    have hliouv_int :
        (∫ s in (0 : ℝ)..T, ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2),
          ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ) =
        T * ∫ x in (-L' / 2)..(L' / 2), ∫ y in (-L' / 2)..(L' / 2), ∫ θ in (-Real.pi)..Real.pi,
          h_ε (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := by
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) T,
          (∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2), ∫ θ in (-Real.pi)..Real.pi,
            Ψ s x y θ) =
          ∫ x in (-L' / 2)..(L' / 2), ∫ y in (-L' / 2)..(L' / 2), ∫ θ in (-Real.pi)..Real.pi,
            h_ε (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) := fun s hs => by
        rw [Set.uIcc_of_le hT.le] at hs
        exact hliouv s ⟨by linarith [hs.1], hs.2⟩
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    have h_ε_le_sm :
        (∫ x in (-L' / 2)..(L' / 2), ∫ y in (-L' / 2)..(L' / 2), ∫ θ in (-Real.pi)..Real.pi,
          h_ε (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤ smNormSq L' μ (magVfX μ lam v) := by
      unfold smNormSq smInner
      have hL_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          h_ε (mk3 p.1.1 p.1.2 p.2) * Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        (hh_cd1.continuous.comp hmk3_p).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hμ.continuous.comp (continuous_mk2_mag.comp continuous_fst))))
      have hR_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          magVfX μ lam v (mk3 p.1.1 p.1.2 p.2) * magVfX μ lam v (mk3 p.1.1 p.1.2 p.2) *
            Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
        ((hmagVfX_cd1.continuous.comp hmk3_p).mul (hmagVfX_cd1.continuous.comp hmk3_p)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (hμ.continuous.comp (continuous_mk2_mag.comp continuous_fst))))
      exact box3_integral_mono hL' hL_c hR_c fun x y θ _ _ => by
        rw [← sq]
        exact mul_le_mul_of_nonneg_right (hh_le_sq (mk3 x y θ)) (Real.exp_pos _).le
    calc smNormSq L μ v
        ≤ T * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
            ∫ s in (0 : ℝ)..T, Ψ s x y θ := hstep1
      _ ≤ T * ∫ s in (0 : ℝ)..T, ∫ x in (-R / 2)..(R / 2), ∫ y in (-R / 2)..(R / 2),
            ∫ θ in (-Real.pi)..Real.pi, Ψ s x y θ := mul_le_mul_of_nonneg_left hstep23 hT.le
      _ = T * (T * ∫ x in (-L' / 2)..(L' / 2), ∫ y in (-L' / 2)..(L' / 2),
            ∫ θ in (-Real.pi)..Real.pi, h_ε (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := by
            rw [hliouv_int]
      _ ≤ T * (T * smNormSq L' μ (magVfX μ lam v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_ε_le_sm hT.le) hT.le
      _ = T ^ 2 * smNormSq (L + 2 * ε) μ (magVfX μ lam v) := by ring
  have hsm_cont : Continuous (fun L' : ℝ => smNormSq L' μ (magVfX μ lam v)) := by
    unfold smNormSq smInner
    have hmk3_p : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) :=
      continuous_mk3_mag.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hF_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        magVfX μ lam v (mk3 p.1.1 p.1.2 p.2) * magVfX μ lam v (mk3 p.1.1 p.1.2 p.2) *
          Real.exp (2 * μ (mk2 p.1.1 p.1.2))) :=
      ((hmagVfX_cd1.continuous.comp hmk3_p).mul (hmagVfX_cd1.continuous.comp hmk3_p)).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (hμ.continuous.comp (continuous_mk2_mag.comp continuous_fst))))
    exact box3_integral_continuous hF_c
  have htend : Tendsto
      (fun n : ℕ => T ^ 2 * smNormSq (L + 2 * (1 / ((n : ℝ) + 1))) μ (magVfX μ lam v))
      atTop (𝓝 (T ^ 2 * smNormSq L μ (magVfX μ lam v))) := by
    have h0 : Tendsto (fun n : ℕ => L + 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 L) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    exact tendsto_const_nhds.mul (hsm_cont.continuousAt.tendsto.comp h0)
  exact ge_of_tendsto htend
    (Eventually.of_forall fun n => hbound_eps (1 / ((n : ℝ) + 1)) (by positivity))

end MagLiouvillePoincare

/-! ## Section 2: Positive-Magnetic-Curvature (`K_mag ≤ κ, κ T² < 1`) X-Ray & Action Rigidity -/

section PositiveMagCurvRigidity

private lemma isPestovAdmissible_vfV {L : ℝ} {u : R3 → ℝ} (hu : ContDiff ℝ 3 u)
    (hadm : IsPestovAdmissible L u) : IsPestovAdmissible L (vfV u) := by
  have hv_per : ∀ p : R3, u (p + mk3 0 0 (2 * Real.pi)) = u p := fun p => by
    have h1 : p + mk3 0 0 (2 * Real.pi) = mk3 (p 0) (p 1) (p 2 + 2 * Real.pi) := by
      ext j; fin_cases j <;> simp [mk3]
    have h2 : mk3 (p 0) (p 1) (p 2) = p := by ext j; fin_cases j <;> rfl
    rw [h1, hadm.1, h2]
  have hzero_line : ∀ x y θ : ℝ, (∀ τ : ℝ, u (mk3 x y (θ + τ)) = 0) → vfV u (mk3 x y θ) = 0 := by
    intro x y θ h0
    have hline : HasDerivAt (fun τ : ℝ => u (mk3 x y (θ + τ))) (vfV u (mk3 x y θ)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => mk3 x y θ + τ • b3 2) (b3 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add (mk3 x y θ)
      have hmk : (fun τ : ℝ => u (mk3 x y (θ + τ))) =
          fun τ : ℝ => u (mk3 x y θ + τ • b3 2) := by
        funext τ; congr 1; ext j; fin_cases j <;> simp [mk3, b3]
      rw [hmk]
      have hfd := (hu.differentiable (by norm_num) (mk3 x y θ + (0 : ℝ) • b3 2)).hasFDerivAt
      simpa [Function.comp_def, vfV, dR] using hfd.comp_hasDerivAt 0 h1
    have hfun : (fun τ : ℝ => u (mk3 x y (θ + τ))) = fun _ => 0 := funext h0
    rw [hfun] at hline; exact hline.unique (hasDerivAt_const 0 0)
  refine ⟨fun x y θ => ?_,
    fun y θ => ⟨hzero_line _ _ _ fun τ => (hadm.2.1 y (θ + τ)).1,
      hzero_line _ _ _ fun τ => (hadm.2.1 y (θ + τ)).2⟩,
    fun x θ => ⟨hzero_line _ _ _ fun τ => (hadm.2.2 x (θ + τ)).1,
      hzero_line _ _ _ fun τ => (hadm.2.2 x (θ + τ)).2⟩⟩
  have hmk : mk3 x y (θ + 2 * Real.pi) = mk3 x y θ + mk3 0 0 (2 * Real.pi) := by
    ext j; fin_cases j <;> simp [mk3]
  rw [hmk]
  have hfd : fderiv ℝ u (mk3 x y θ + mk3 0 0 (2 * Real.pi)) = fderiv ℝ u (mk3 x y θ) := by
    have h1 := ((hu.differentiable (by norm_num)
      (mk3 x y θ + mk3 0 0 (2 * Real.pi))).hasFDerivAt.comp (mk3 x y θ)
      ((hasFDerivAt_id (mk3 x y θ)).add_const (mk3 0 0 (2 * Real.pi)))).fderiv
    have hcomp : u ∘ (fun z : R3 => id z + mk3 0 0 (2 * Real.pi)) = u := funext hv_per
    rw [hcomp] at h1; simpa using h1.symm
  unfold vfV dR; rw [hfd]

/-- **2D Positive-Magnetic-Curvature X-Ray Solenoidal Injectivity (`K_mag ≤ κ, κ T² < 1`):**
Breaks the `K_mag ≤ 0` barrier! On ANY curved magnetic domain `(Q_L, e^{2μ} I₂, lam)` whose
magnetic curvature satisfies `magCurv2D μ lam ≤ κ` (allowing **strictly positive `K_mag > 0`**!)
with `0 ≤ κ` and `κ * T² < 1`: vanishing curved magnetic geodesic integral data forces `f = 0`
and `α = dψ` (`ψ|_{∂Q_L} = 0`) — with ZERO assumed transport solution `u` and ZERO assumed
Poincaré constant `C_P`! -/
theorem magnetic_xray_injective_positive_curv_2D {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {μ lam : R2 → ℝ} (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquare (L / 2) hM hKLip)
    (hesc : HasUniformMagEscapeTime L T hM hKLip)
    {f α₀ α₁ : R2 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀) (hα₁ : ContDiff ℝ 3 α₁)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ α₀ q = 0 ∧ α₁ q = 0)
    (hxray : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∫ t in (-T)..T, (f (xy2 (magGeodesicFlow2D hM hKLip t p)) +
        oneFormEval μ α₀ α₁ (magGeodesicFlow2D hM hKLip t p)) = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ α₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ α₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  let F : R3 → ℝ := fun p => f (xy2 p) + oneFormEval μ α₀ α₁ p
  have hF_cd : ContDiff ℝ 3 F := by
    have hE : ContDiff ℝ 3 (fun p : R3 => Real.exp (-μ (xy2 p))) :=
      ((hμ.comp (contDiff_xy2.of_le le_top)).neg).exp
    have hc : ContDiff ℝ 3 (fun p : R3 => Real.cos (p 2)) :=
      (Real.contDiff_cos.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le
        le_top
    have hs : ContDiff ℝ 3 (fun p : R3 => Real.sin (p 2)) :=
      (Real.contDiff_sin.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le
        le_top
    exact (hf.comp (contDiff_xy2.of_le le_top)).add
      (hE.mul (((hα₀.comp (contDiff_xy2.of_le le_top)).mul hc).add
        ((hα₁.comp (contDiff_xy2.of_le le_top)).mul hs)))
  have hF_per : ∀ p : R3, F (p + mk3 0 0 (2 * Real.pi)) = F p := fun p => by
    have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
    dsimp only [F]; unfold oneFormEval
    rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hF_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → F p = 0 := fun p hp => by
    obtain ⟨hf0, hα0, hα1⟩ := hsupp (xy2 p) (by simpa [xy2, mk2] using hp)
    dsimp only [F]; unfold oneFormEval; rw [hf0, hα0, hα1]; ring
  obtain ⟨u, hu, hadm, _, htrans⟩ :=
    magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW hconv hesc
      hF_cd hF_per hF_supp hxray
  have hW_c1 : IsBoundedContDiff 1 (magGeodesicVecField μ lam) :=
    ⟨hW.1.of_le (by norm_num), fun k hk => hW.2 k (by omega)⟩
  have hVu_cd2 : ContDiff ℝ 2 (vfV u) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp
      (hu.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
  have hVu_adm : IsPestovAdmissible L (vfV u) := isPestovAdmissible_vfV hu hadm
  have hpoinV := curved_mag_geodesic_poincare_2D hL (hμ.of_le (by norm_num)) hlam.continuous
    hM hKLip hW_c1 hesc hVu_cd2 hVu_adm
  have h2d := magnetic_xray_solenoidal_injective_2D hL (sq_nonneg T) hκ hsmall hμ hlam hK
    hu hadm hpoinV (hf.of_le (by norm_num)) (hα₀.of_le (by norm_num)) (hα₁.of_le (by norm_num))
    htrans
  exact ⟨fun q => -u (mk3 (q 0) (q 1) 0), h2d⟩

/-- **2D Positive-Magnetic-Curvature Boundary Action Deformation Rigidity (`K_mag ≤ κ, κ T² < 1`):**
Combines `magCurveAction2D_first_variation` with `magnetic_xray_injective_positive_curv_2D` to
establish boundary action deformation rigidity even when `K_mag > 0`! -/
theorem magBoundaryAction_deformation_rigidity_positive_curv_2D {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {μ_s α₀_s α₁_s : ℝ × R2 → ℝ} (hμ_s : ContDiff ℝ 1 μ_s) (hα₀_s : ContDiff ℝ 1 α₀_s)
    (hα₁_s : ContDiff ℝ 1 α₁_s)
    {μ α₀ α₁ lam f β₀ β₁ : R2 → ℝ}
    (hμ : ContDiff ℝ 3 μ) (hlam : ContDiff ℝ 2 lam)
    (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀) (hβ₁ : ContDiff ℝ 3 β₁)
    (hμ0 : ∀ q, μ_s (0, q) = μ q) (hα₀0 : ∀ q, α₀_s (0, q) = α₀ q) (hα₁0 : ∀ q, α₁_s (0, q) = α₁ q)
    (hfs : ∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f q)
    (hβ₀s : ∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ q)
    (hβ₁s : ∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ q)
    (hlam_eq : ∀ q : R2, lam q = Real.exp (-2 * μ q) * (d2 1 α₀ q - d2 0 α₁ q))
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D μ lam (mk3 x y θ) ≤ κ)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hW : IsBoundedContDiff 3 (magGeodesicVecField μ lam))
    (hconv : IsMagConvexSquare (L / 2) hM hKLip)
    (hesc : HasUniformMagEscapeTime L T hM hKLip)
    (hsupp : ∀ q : R2, ¬ (|q 0| < L / 2 ∧ |q 1| < L / 2) → f q = 0 ∧ β₀ q = 0 ∧ β₁ q = 0)
    (hstat : ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
      ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
        (∀ t, γ_s (0, t) = xy2 (magGeodesicFlow2D hM hKLip t p)) ∧
        (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
        deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
          (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R2 → ℝ, ContDiff ℝ 3 ψ ∧
      (∀ y, ψ (mk2 (L / 2) y) = 0 ∧ ψ (mk2 (-L / 2) y) = 0) ∧
      (∀ x, ψ (mk2 x (L / 2)) = 0 ∧ ψ (mk2 x (-L / 2)) = 0) ∧
      ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        f (mk2 x y) = 0 ∧ β₀ (mk2 x y) = d2 0 ψ (mk2 x y) ∧ β₁ (mk2 x y) = d2 1 ψ (mk2 x y) := by
  refine magnetic_xray_injective_positive_curv_2D hL hκ hsmall hμ hlam hK hM hKLip hW hconv hesc
    hf hβ₀ hβ₁ hsupp fun p hp0 hp1 => ?_
  obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
  have hfv := magCurveAction2D_first_variation hesc.1 hμ_s hα₀_s hα₁_s hμ0 hα₀0 hα₁0
    hfs hβ₀s hβ₁s hlam_eq hM hKLip p hγs hγ0 hfixL hfixR
  rw [← hfv.deriv, hd0]

end PositiveMagCurvRigidity

section PositiveMagCurv3D

/-- **3D Positive-Magnetic-Curvature X-Ray Solenoidal Injectivity (`K_mag ≤ κ, κ T² < 1`):**
Extends 3D curved magnetic solenoidal injectivity from vanishing magnetic geodesic integral data
into the **strictly positive magnetic curvature** regime (`K_mag ≤ κ`, `κ * T² < 1`, ZERO assumed
`u`, ZERO assumed `C_P`) across horizontal (`z`-slice) and vertical (`x`-slice) planes! -/
theorem magnetic_xray_injective_positive_curv_3D {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f α₀ α₁ α₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hα₀ : ContDiff ℝ 3 α₀)
    (hα₁ : ContDiff ℝ 3 α₁) (hα₂ : ContDiff ℝ 3 α₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      f p = 0 ∧ α₀ p = 0 ∧ α₁ p = 0 ∧ α₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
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
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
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
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (α₂ (mk3 x y z))
          (Set.Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  have hlinZ : ∀ z : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 (q 0) (q 1) z) := fun z => by
    have heq : (fun q : R2 => mk3 (q 0) (q 1) z) =
        fun q => q 0 • b3 0 + q 1 • b3 1 + z • b3 2 := by
      funext q; ext k; fin_cases k <;> simp [mk3, b3]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul
      contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul
        contDiff_const)).add contDiff_const
  have hlinX : ∀ x : ℝ, ContDiff ℝ 3 (fun q : R2 => mk3 x (q 0) (q 1)) := fun x => by
    have heq : (fun q : R2 => mk3 x (q 0) (q 1)) =
        fun q => x • b3 0 + q 0 • b3 1 + q 1 • b3 2 := by
      funext q; ext k; fin_cases k <;> simp [mk3, b3]
    rw [heq]
    exact (contDiff_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul
        contDiff_const)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const)
  have hZ_ex : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
        smNormSq L (μZ z) (vfV u) ≤ T ^ 2 * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV u)) ∧
        ∀ p : R3, magVfX (μZ z) (lamZ z) u p =
          -(f (mk3 (p 0) (p 1) z) +
            oneFormEval (μZ z) (fun q => α₀ (mk3 (q 0) (q 1) z))
              (fun q => α₁ (mk3 (q 0) (q 1) z)) p) := by
    intro z hz
    obtain ⟨hμz, hlamz, _, M, K, hM, hKLip, hW, hconv, hesc, hxray⟩ := hZ z hz
    let fz : R2 → ℝ := fun q => f (mk3 (q 0) (q 1) z)
    let a0z : R2 → ℝ := fun q => α₀ (mk3 (q 0) (q 1) z)
    let a1z : R2 → ℝ := fun q => α₁ (mk3 (q 0) (q 1) z)
    let Fz : R3 → ℝ := fun p => fz (xy2 p) + oneFormEval (μZ z) a0z a1z p
    have hFz : ContDiff ℝ 3 Fz := by
      have hE : ContDiff ℝ 3 (fun p : R3 => Real.exp (-μZ z (xy2 p))) :=
        ((hμz.comp (contDiff_xy2.of_le le_top)).neg).exp
      have hc : ContDiff ℝ 3 (fun p : R3 => Real.cos (p 2)) :=
        (Real.contDiff_cos.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      have hs : ContDiff ℝ 3 (fun p : R3 => Real.sin (p 2)) :=
        (Real.contDiff_sin.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      exact ((hf.comp (hlinZ z)).comp (contDiff_xy2.of_le le_top)).add
        (hE.mul ((((hα₀.comp (hlinZ z)).comp (contDiff_xy2.of_le le_top)).mul hc).add
          (((hα₁.comp (hlinZ z)).comp (contDiff_xy2.of_le le_top)).mul hs)))
    have hFz_per : ∀ p : R3, Fz (p + mk3 0 0 (2 * Real.pi)) = Fz p := fun p => by
      have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
        ext j; fin_cases j <;> simp [xy2, mk2, mk3]
      have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
      dsimp only [Fz]; unfold oneFormEval
      rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hFz_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → Fz p = 0 := fun p hp => by
      have h3 : ¬ (|mk3 (p 0) (p 1) z 0| < L / 2 ∧ |mk3 (p 0) (p 1) z 1| < L / 2 ∧
          |mk3 (p 0) (p 1) z 2| < L / 2) := fun ⟨h0, h1, _⟩ => hp ⟨h0, h1⟩
      obtain ⟨hf0, hα0, hα1, _⟩ := hsupp _ h3
      simp [Fz, fz, a0z, a1z, oneFormEval, hf0, hα0, hα1]
    obtain ⟨u, hu, hadm, _, htrans⟩ :=
      magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW hconv hesc
        hFz hFz_per hFz_supp hxray
    have hW_c1 : IsBoundedContDiff 1 (magGeodesicVecField (μZ z) (lamZ z)) :=
      ⟨hW.1.of_le (by norm_num), fun k hk => hW.2 k (by omega)⟩
    have hVu_cd2 : ContDiff ℝ 2 (vfV u) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp
        (hu.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
    have hVu_adm : IsPestovAdmissible L (vfV u) := isPestovAdmissible_vfV hu hadm
    have hpoinV := curved_mag_geodesic_poincare_2D hL (hμz.of_le (by norm_num)) hlamz.continuous
      hM hKLip hW_c1 hesc hVu_cd2 hVu_adm
    exact ⟨u, hu, hadm, hpoinV, htrans⟩
  have hX_ex : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ∃ u : R3 → ℝ, ContDiff ℝ 3 u ∧ IsPestovAdmissible L u ∧
        smNormSq L (μX x) (vfV u) ≤ T ^ 2 * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV u)) ∧
        ∀ p : R3, magVfX (μX x) (lamX x) u p =
          -(f (mk3 x (p 0) (p 1)) +
            oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
              (fun q => α₂ (mk3 x (q 0) (q 1))) p) := by
    intro x hx
    obtain ⟨hμx, hlamx, _, M, K, hM, hKLip, hW, hconv, hesc, hxray⟩ := hX x hx
    let fx : R2 → ℝ := fun q => f (mk3 x (q 0) (q 1))
    let a1x : R2 → ℝ := fun q => α₁ (mk3 x (q 0) (q 1))
    let a2x : R2 → ℝ := fun q => α₂ (mk3 x (q 0) (q 1))
    let Fx : R3 → ℝ := fun p => fx (xy2 p) + oneFormEval (μX x) a1x a2x p
    have hFx : ContDiff ℝ 3 Fx := by
      have hE : ContDiff ℝ 3 (fun p : R3 => Real.exp (-μX x (xy2 p))) :=
        ((hμx.comp (contDiff_xy2.of_le le_top)).neg).exp
      have hc : ContDiff ℝ 3 (fun p : R3 => Real.cos (p 2)) :=
        (Real.contDiff_cos.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      have hs : ContDiff ℝ 3 (fun p : R3 => Real.sin (p 2)) :=
        (Real.contDiff_sin.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).of_le le_top
      exact ((hf.comp (hlinX x)).comp (contDiff_xy2.of_le le_top)).add
        (hE.mul ((((hα₁.comp (hlinX x)).comp (contDiff_xy2.of_le le_top)).mul hc).add
          (((hα₂.comp (hlinX x)).comp (contDiff_xy2.of_le le_top)).mul hs)))
    have hFx_per : ∀ p : R3, Fx (p + mk3 0 0 (2 * Real.pi)) = Fx p := fun p => by
      have hxy : xy2 (p + mk3 0 0 (2 * Real.pi)) = xy2 p := by
        ext j; fin_cases j <;> simp [xy2, mk2, mk3]
      have h2 : (p + mk3 0 0 (2 * Real.pi)) 2 = p 2 + 2 * Real.pi := by simp [mk3]
      dsimp only [Fx]; unfold oneFormEval
      rw [hxy, h2, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hFx_supp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2) → Fx p = 0 := fun p hp => by
      have h3 : ¬ (|mk3 x (p 0) (p 1) 0| < L / 2 ∧ |mk3 x (p 0) (p 1) 1| < L / 2 ∧
          |mk3 x (p 0) (p 1) 2| < L / 2) := fun ⟨_, h1, h2⟩ => hp ⟨h1, h2⟩
      obtain ⟨hf0, _, hα1, hα2⟩ := hsupp _ h3
      simp [Fx, fx, a1x, a2x, oneFormEval, hf0, hα1, hα2]
    obtain ⟨u, hu, hadm, _, htrans⟩ :=
      magGeodesic_flow_transport_solution_of_vanishing_xray hL hM hKLip hW hconv hesc
        hFx hFx_per hFx_supp hxray
    have hW_c1 : IsBoundedContDiff 1 (magGeodesicVecField (μX x) (lamX x)) :=
      ⟨hW.1.of_le (by norm_num), fun k hk => hW.2 k (by omega)⟩
    have hVu_cd2 : ContDiff ℝ 2 (vfV u) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 2)).contDiff.comp
        (hu.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
    have hVu_adm : IsPestovAdmissible L (vfV u) := isPestovAdmissible_vfV hu hadm
    have hpoinV := curved_mag_geodesic_poincare_2D hL (hμx.of_le (by norm_num)) hlamx.continuous
      hM hKLip hW_c1 hesc hVu_cd2 hVu_adm
    exact ⟨u, hu, hadm, hpoinV, htrans⟩
  classical
  let uZ : ℝ → R3 → ℝ := fun z =>
    if hz : z ∈ Set.Icc (-L / 2) (L / 2) then (hZ_ex z hz).choose else fun _ => 0
  let uX : ℝ → R3 → ℝ := fun x =>
    if hx : x ∈ Set.Icc (-L / 2) (L / 2) then (hX_ex x hx).choose else fun _ => 0
  have hZ_pack : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ContDiff ℝ 3 (uZ z) ∧ IsPestovAdmissible L (uZ z) ∧
      smNormSq L (μZ z) (vfV (uZ z)) ≤
        T ^ 2 * smNormSq L (μZ z) (magVfX (μZ z) (lamZ z) (vfV (uZ z))) ∧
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
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ContDiff ℝ 3 (uX x) ∧ IsPestovAdmissible L (uX x) ∧
      smNormSq L (μX x) (vfV (uX x)) ≤
        T ^ 2 * smNormSq L (μX x) (magVfX (μX x) (lamX x) (vfV (uX x))) ∧
      ∀ p : R3, magVfX (μX x) (lamX x) (uX x) p =
        -(f (mk3 x (p 0) (p 1)) +
          oneFormEval (μX x) (fun q => α₁ (mk3 x (q 0) (q 1)))
            (fun q => α₂ (mk3 x (q 0) (q 1))) p) := fun x hx => by
    have hsp := (hX_ex x hx).choose_spec
    have hux : uX x = (hX_ex x hx).choose := dite_eq_left hx
    rw [hux]
    exact ⟨(hX x hx).1, (hX x hx).2.1, (hX x hx).2.2.1, hsp⟩
  have h3d := magnetic_xray_solenoidal_injective_3D hL (sq_nonneg T) hκ hsmall
    (hf.of_le (by norm_num)) (hα₀.of_le (by norm_num)) (hα₁.of_le (by norm_num))
    (hα₂.of_le (by norm_num)) hZ_pack hX_pack
  refine ⟨fun p => -uZ (p 2) (mk3 (p 0) (p 1) 0), ?_, h3d.2.1, h3d.2.2.1, h3d.2.2.2⟩
  intro x hx y hy z hz
  obtain ⟨hf0, _, hd0, hd1, hd2⟩ := h3d.1 x hx y hy z hz
  exact ⟨hf0, hd0, hd1, hd2⟩

end PositiveMagCurv3D

/-- **3D Positive-Magnetic-Curvature Boundary Action Deformation Rigidity (`K_mag ≤ κ, κ T² < 1`):**
Combines `magCurveAction2D_first_variation` with `magnetic_xray_injective_positive_curv_3D` to
establish 3D boundary action deformation rigidity even in the strictly positive magnetic curvature
regime (`K_mag > 0`, `K_mag ≤ κ`, `κ T² < 1`), with ZERO assumed transport solution `u` and ZERO
assumed Poincaré constant `C_P`! -/
theorem magBoundaryAction_deformation_rigidity_positive_curv_3D {L T κ : ℝ} (hL : 0 < L)
    (hκ : 0 ≤ κ) (hsmall : κ * T ^ 2 < 1)
    {f β₀ β₁ β₂ : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hβ₀ : ContDiff ℝ 3 β₀)
    (hβ₁ : ContDiff ℝ 3 β₁) (hβ₂ : ContDiff ℝ 3 β₂)
    (hsupp : ∀ p : R3, ¬ (|p 0| < L / 2 ∧ |p 1| < L / 2 ∧ |p 2| < L / 2) →
      f p = 0 ∧ β₀ p = 0 ∧ β₁ p = 0 ∧ β₂ p = 0)
    {μZ lamZ : ℝ → R2 → ℝ}
    (hZ : ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μZ z) ∧ ContDiff ℝ 2 (lamZ z) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μZ z) (lamZ z) (mk3 x y θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ) (M K : ℝ≥0)
        (hM : ∀ p, ‖magGeodesicVecField (μZ z) (lamZ z) p‖ ≤ M)
        (hKLip : LipschitzWith K (magGeodesicVecField (μZ z) (lamZ z))),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μZ z q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₀ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₁ (mk3 (q 0) (q 1) z)) ∧
        (∀ q, lamZ z q = Real.exp (-2 * μZ z q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μZ z) (lamZ z)) ∧
        IsMagConvexSquare (L / 2) hM hKLip ∧
        HasUniformMagEscapeTime L T hM hKLip ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (magGeodesicFlow2D hM hKLip t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0)
    {μX lamX : ℝ → R2 → ℝ}
    (hX : ∀ x ∈ Set.Icc (-L / 2) (L / 2),
      ContDiff ℝ 3 (μX x) ∧ ContDiff ℝ 2 (lamX x) ∧
      (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, magCurv2D (μX x) (lamX x) (mk3 y z θ) ≤ κ) ∧
      ∃ (μ_s α₀_s α₁_s : ℝ × R2 → ℝ) (α₀ α₁ : R2 → ℝ) (M K : ℝ≥0)
        (hM : ∀ p, ‖magGeodesicVecField (μX x) (lamX x) p‖ ≤ M)
        (hKLip : LipschitzWith K (magGeodesicVecField (μX x) (lamX x))),
        ContDiff ℝ 1 μ_s ∧ ContDiff ℝ 1 α₀_s ∧ ContDiff ℝ 1 α₁_s ∧
        (∀ q, μ_s (0, q) = μX x q) ∧ (∀ q, α₀_s (0, q) = α₀ q) ∧ (∀ q, α₁_s (0, q) = α₁ q) ∧
        (∀ q, fderiv ℝ μ_s (0, q) (1, 0) = f (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₀_s (0, q) (1, 0) = β₁ (mk3 x (q 0) (q 1))) ∧
        (∀ q, fderiv ℝ α₁_s (0, q) (1, 0) = β₂ (mk3 x (q 0) (q 1))) ∧
        (∀ q, lamX x q = Real.exp (-2 * μX x q) * (d2 1 α₀ q - d2 0 α₁ q)) ∧
        IsBoundedContDiff 3 (magGeodesicVecField (μX x) (lamX x)) ∧
        IsMagConvexSquare (L / 2) hM hKLip ∧
        HasUniformMagEscapeTime L T hM hKLip ∧
        ∀ p : R3, |p 0| ≤ L → |p 1| ≤ L →
          ∃ γ_s : ℝ × ℝ → R2, ContDiff ℝ 2 γ_s ∧
            (∀ t, γ_s (0, t) = xy2 (magGeodesicFlow2D hM hKLip t p)) ∧
            (∀ s, γ_s (s, -T) = γ_s (0, -T)) ∧ (∀ s, γ_s (s, T) = γ_s (0, T)) ∧
            deriv (fun s => magCurveAction2D (fun q => μ_s (s, q)) (fun q => α₀_s (s, q))
              (fun q => α₁_s (s, q)) (fun t => γ_s (s, t)) (-T) T) 0 = 0) :
    ∃ ψ : R3 → ℝ,
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        f (mk3 x y z) = 0 ∧
        HasDerivAt (fun s => ψ (mk3 s y z)) (β₀ (mk3 x y z)) x ∧
        HasDerivAt (fun s => ψ (mk3 x s z)) (β₁ (mk3 x y z)) y ∧
        HasDerivWithinAt (fun s => ψ (mk3 x y s)) (β₂ (mk3 x y z))
          (Set.Icc (-L / 2) (L / 2)) z) ∧
      (∀ y, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 (L / 2) y z) = 0 ∧ ψ (mk3 (-L / 2) y z) = 0) ∧
      (∀ x, ∀ z ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x (L / 2) z) = 0 ∧ ψ (mk3 x (-L / 2) z) = 0) ∧
      (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ψ (mk3 x y (L / 2)) = 0 ∧ ψ (mk3 x y (-L / 2)) = 0) := by
  refine magnetic_xray_injective_positive_curv_3D (T := T) hL hκ hsmall hf hβ₀ hβ₁ hβ₂ hsupp
    (μZ := μZ) (lamZ := lamZ) ?_ (μX := μX) (lamX := lamX) ?_
  · intro z hz
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ0s, hβ1s, hlam_eq, hW, hconv, hesc, hstat⟩ := hZ z hz
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW, hconv, hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    have hfv := magCurveAction2D_first_variation hesc.1 hμs hα0s hα1s hμ0 hα00 hα10
      hfs hβ0s hβ1s hlam_eq hM hKLip p hγs hγ0 hfixL hfixR
    rw [← hfv.deriv, hd0]
  · intro x hx
    obtain ⟨hμ, hlam, hK, μ_s, α₀_s, α₁_s, α₀, α₁, M, K, hM, hKLip,
      hμs, hα0s, hα1s, hμ0, hα00, hα10, hfs, hβ1s, hβ2s, hlam_eq, hW, hconv, hesc, hstat⟩ := hX x hx
    refine ⟨hμ, hlam, hK, M, K, hM, hKLip, hW, hconv, hesc, fun p hp0 hp1 => ?_⟩
    obtain ⟨γ_s, hγs, hγ0, hfixL, hfixR, hd0⟩ := hstat p hp0 hp1
    have hfv := magCurveAction2D_first_variation hesc.1 hμs hα0s hα1s hμ0 hα00 hα10
      hfs hβ1s hβ2s hlam_eq hM hKLip p hγs hγ0 hfixL hfixR
    rw [← hfv.deriv, hd0]

/-! ## Section 3: Concrete Strictly Positive Magnetic Curvature (`K_mag > 0`) Witness -/

section PositiveMagCurvWitness

/-- Explicit closed-form `C^∞(ℝ²)` magnetic vector potential `α₁(x, y) = A cos(ω x) / (1 + r²)²`
paired with `α₀ ≡ 0` on the conformal background `μ = hypConfFactor ε`. -/
noncomputable def posMagPot1 (A ω : ℝ) (q : R2) : ℝ :=
  A * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2

/-- Closed-form Lorentz magnetic field `λ_{ε,A,ω} = -e^{-2 μ_ε} ∂_x (posMagPot1 A ω)` on `ℝ²`:
`λ(x, y) = e^{-2 μ_ε(x, y)} * (A ω sin(ω x) / (1 + r²)² + 4 A x cos(ω x) / (1 + r²)³)`. -/
noncomputable def posMagField (ε A ω : ℝ) (q : R2) : ℝ :=
  Real.exp (-2 * hypConfFactor ε q) *
    (A * ω * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 +
      4 * A * q 0 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3)

lemma posMagPot1_contDiff (A ω : ℝ) : ContDiff ℝ ⊤ (posMagPot1 A ω) := by
  have hq0 : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hq1 : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hden : ContDiff ℝ ⊤ (fun q : R2 => (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2) :=
    ((contDiff_const.add (hq0.pow 2)).add (hq1.pow 2)).pow 2
  exact ((contDiff_const (c := A)).mul (Real.contDiff_cos.comp (contDiff_const.mul hq0))).div
    hden (fun q => pow_ne_zero 2 (by positivity))

/-- Exact curl identity: `e^{-2 μ_ε} (∂_y 0 - ∂_x (posMagPot1 A ω)) = posMagField ε A ω` on `ℝ²`. -/
theorem posMagPot_curl_eq_posMagField (ε A ω : ℝ) (q : R2) :
    Real.exp (-2 * hypConfFactor ε q) *
      (d2 1 (fun _ : R2 => (0 : ℝ)) q - d2 0 (posMagPot1 A ω) q) = posMagField ε A ω q := by
  have hd1_zero : d2 1 (fun _ : R2 => (0 : ℝ)) q = 0 := by
    unfold d2; simp
  have hd0 : d2 0 (posMagPot1 A ω) q =
      -(A * ω * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 +
        4 * A * q 0 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) := by
    set x := q 0
    set y := q 1
    set s := 1 + x ^ 2 + y ^ 2
    have hs_pos : 0 < s := by positivity
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hfd := ((posMagPot1_contDiff A ω).differentiable (by simp)
      (q + (0 : ℝ) • e2 0)).hasFDerivAt
    have hd_lhs : HasDerivAt (fun t : ℝ => posMagPot1 A ω (q + t • e2 0))
        (d2 0 (posMagPot1 A ω) q) 0 := by
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have hfun : (fun t : ℝ => posMagPot1 A ω (q + t • e2 0)) =
        fun t => A * Real.cos (ω * (x + t)) / (1 + (x + t) ^ 2 + y ^ 2) ^ 2 := by
      funext t; simp [posMagPot1, x, y, e2]
    have hxt : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x
    have hnum : HasDerivAt (fun t : ℝ => A * Real.cos (ω * (x + t)))
        (-A * ω * Real.sin (ω * x)) 0 := by
      have h1 := ((Real.hasDerivAt_cos (ω * (x + 0))).comp 0 (hxt.const_mul ω)).const_mul A
      refine h1.congr_deriv ?_; simp only [add_zero]; ring
    have hden : HasDerivAt (fun t : ℝ => (1 + (x + t) ^ 2 + y ^ 2) ^ 2) (4 * x * s) 0 := by
      have hst : HasDerivAt (fun t : ℝ => 1 + (x + t) ^ 2 + y ^ 2) (2 * x) 0 := by
        have h := ((hxt.pow 2).const_add 1).add_const (y ^ 2)
        exact h.congr_deriv (by simp only [add_zero]; ring)
      have h := hst.pow 2
      refine h.congr_deriv ?_; simp only [add_zero]; dsimp only [s]; ring
    have hdiv := hnum.div hden (by simpa [s] using pow_ne_zero 2 hs_pos.ne')
    rw [hfun] at hd_lhs
    rw [hd_lhs.unique hdiv]
    simp only [add_zero]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have h1 : 1 + x ^ 2 + y ^ 2 = s := rfl
    rw [h1]; field_simp [hs_ne]; ring
  rw [hd1_zero, hd0]; unfold posMagField; ring

/-- Pointwise decay bound: for `ε ≥ 0`, `|posMagField ε A ω q| ≤ (|A| * (|ω| + 2)) / (1 + r²)²`. -/
lemma abs_posMagField_le {ε A ω : ℝ} (hε : 0 ≤ ε) (q : R2) :
    |posMagField ε A ω q| ≤
      (|A| * (|ω| + 2)) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := by
  set x := q 0
  set y := q 1
  set s := 1 + x ^ 2 + y ^ 2
  have hs_pos : 0 < s := by positivity
  have hμ_nn : 0 ≤ hypConfFactor ε q := by
    unfold hypConfFactor
    exact mul_nonneg hε (Real.log_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y]))
  have hexp_le : Real.exp (-2 * hypConfFactor ε q) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hx_le : |x| / s ≤ 1 / 2 := by
    rw [div_le_iff₀ hs_pos]
    have h1 : (|x| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    dsimp only [s]; nlinarith [sq_nonneg y]
  unfold posMagField
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |A * ω * Real.sin (ω * x) / s ^ 2 + 4 * A * x * Real.cos (ω * x) / s ^ 3| ≤
      (|A| * (|ω| + 2)) / s ^ 2 := by
    have ht1 : |A * ω * Real.sin (ω * x) / s ^ 2| ≤ |A| * |ω| / s ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hs_pos 2), abs_mul, abs_mul]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs_pos.le 2)
      calc |A| * |ω| * |Real.sin (ω * x)| ≤ |A| * |ω| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = |A| * |ω| := mul_one _
    have ht2 : |4 * A * x * Real.cos (ω * x) / s ^ 3| ≤ (2 * |A|) / s ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hs_pos 3), abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |A| * |x| * |Real.cos (ω * x)| / s ^ 3
          ≤ 4 * |A| * |x| * 1 / s ^ 3 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (pow_nonneg hs_pos.le 3)
        _ = 4 * |A| * (|x| / s) / s ^ 2 := by field_simp [hs_pos.ne']
        _ ≤ 4 * |A| * (1 / 2) / s ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx_le (by positivity)) (pow_nonneg hs_pos.le 2)
        _ = 2 * |A| / s ^ 2 := by ring
    calc |A * ω * Real.sin (ω * x) / s ^ 2 + 4 * A * x * Real.cos (ω * x) / s ^ 3|
        ≤ |A * ω * Real.sin (ω * x) / s ^ 2| + |4 * A * x * Real.cos (ω * x) / s ^ 3| :=
          abs_add_le _ _
      _ ≤ |A| * |ω| / s ^ 2 + 2 * |A| / s ^ 2 := add_le_add ht1 ht2
      _ = (|A| * (|ω| + 2)) / s ^ 2 := by ring
  calc Real.exp (-2 * hypConfFactor ε q) *
        |A * ω * Real.sin (ω * x) / s ^ 2 + 4 * A * x * Real.cos (ω * x) / s ^ 3|
      ≤ 1 * ((|A| * (|ω| + 2)) / s ^ 2) :=
        mul_le_mul hexp_le htri (abs_nonneg _) (by norm_num)
    _ = (|A| * (|ω| + 2)) / s ^ 2 := one_mul _

/-- Helper: `IsBoundedContDiff n` on `R2 → ℝ` for addition, scaling, product, and induction. -/
private lemma isBoundedContDiff_R2_add {n : ℕ} {f g : R2 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun q => f q + g q) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  obtain ⟨Cg, hCg⟩ := hg.2 k hk
  refine ⟨Cf + Cg, fun q => ?_⟩
  rw [show (fun x => f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hk)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hCf q) (hCg q))

private lemma isBoundedContDiff_R2_const_mul {n : ℕ} (c : ℝ) {f : R2 → ℝ}
    (hf : IsBoundedContDiff n f) : IsBoundedContDiff n (fun q => c * f q) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  obtain ⟨Cf, hCf⟩ := hf.2 k hk
  refine ⟨|c| * Cf, fun q => ?_⟩
  have heq : (fun x : R2 => c * f x) = c • f := funext fun _ => rfl
  rw [heq, iteratedFDeriv_const_smul_apply (hf.1.of_le (by exact_mod_cast hk)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hCf q) (abs_nonneg c)

private lemma isBoundedContDiff_R2_mul {n : ℕ} {f g : R2 → ℝ}
    (hf : IsBoundedContDiff n f) (hg : IsBoundedContDiff n g) :
    IsBoundedContDiff n (fun q => f q * g q) := by
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  have hC : ∀ i : ℕ, ∃ C, i ≤ k → ∀ q : R2, ‖iteratedFDeriv ℝ i f q‖ ≤ C := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨C, hCi⟩ := hf.2 i (hi.trans hk); exact ⟨C, fun _ => hCi⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  have hD : ∀ i : ℕ, ∃ C, i ≤ k → ∀ q : R2, ‖iteratedFDeriv ℝ i g q‖ ≤ C := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨C, hCi⟩ := hg.2 i (hi.trans hk); exact ⟨C, fun _ => hCi⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose Cf hCf using hC
  choose Cg hCg using hD
  refine ⟨‖ContinuousLinearMap.mul ℝ ℝ‖ *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i), fun q => ?_⟩
  have hbi := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear
    (hf.1.of_le (by exact_mod_cast hk)) (hg.1.of_le (by exact_mod_cast hk)) q (n := k) le_rfl
  refine hbi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : k - i ≤ k := Nat.sub_le k i
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hCf i hi' q) (Nat.cast_nonneg _))
    (hCg (k - i) hsub q) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      ((norm_nonneg _).trans (hCf i hi' q)))

private lemma isBoundedContDiff_R2_succ {n : ℕ} {f : R2 → ℝ}
    (h0 : ∃ C, ∀ q : R2, |f q| ≤ C) (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hd0 : IsBoundedContDiff n (d2 0 f)) (hd1 : IsBoundedContDiff n (d2 1 f)) :
    IsBoundedContDiff (n + 1) f := by
  refine ⟨hf, fun k hk => ?_⟩
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := h0
    refine ⟨C, fun q => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hC q
  | succ m =>
    have hm : m ≤ n := Nat.succ_le_succ_iff.mp hk
    obtain ⟨C0, hC0⟩ := hd0.2 m hm
    obtain ⟨C1, hC1⟩ := hd1.2 m hm
    refine ⟨C0 + C1, fun q => ?_⟩
    have hfd_eq : fderiv ℝ f =
        fun x => d2 0 f x • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ) +
          d2 1 f x • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ) := by
      funext x; ext v
      have hv : v = v 0 • e2 0 + v 1 • e2 1 := by ext j; fin_cases j <;> simp [e2]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, d2, smul_eq_mul, mul_comm]
    have heq_norm : ‖iteratedFDeriv ℝ (m + 1) f q‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ f) q‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [heq_norm, hfd_eq]
    set P0 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    set P1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hsmul0 : ∀ (g : R2 → ℝ) (P : R2 →L[ℝ] ℝ), ContDiff ℝ m g →
        ‖iteratedFDeriv ℝ m (fun x => g x • P) q‖ ≤ ‖iteratedFDeriv ℝ m g q‖ * ‖P‖ := by
      intro g P hg
      set L : ℝ →L[ℝ] (R2 →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) P
      have hfun : (fun x => g x • P) = L ∘ g := funext fun x => by simp [L]
      rw [hfun, L.iteratedFDeriv_comp_left hg.contDiffAt le_rfl]
      refine (L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ m g q)).trans ?_
      have hL : ‖L‖ ≤ ‖P‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun r => by
        simp [L, norm_smul, mul_comm]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hL (norm_nonneg (iteratedFDeriv ℝ m g q))
    have hP0 : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [P0] using PiLp.norm_apply_le v (0 : Fin 2)
    have hP1 : ‖P1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [P1] using PiLp.norm_apply_le v (1 : Fin 2)
    have hcd0 : ContDiff ℝ m (fun x => d2 0 f x • P0) :=
      (hd0.1.of_le (by exact_mod_cast hm)).smul contDiff_const
    have hcd1 : ContDiff ℝ m (fun x => d2 1 f x • P1) :=
      (hd1.1.of_le (by exact_mod_cast hm)).smul contDiff_const
    rw [show (fun x => d2 0 f x • P0 + d2 1 f x • P1) =
        (fun x => d2 0 f x • P0) + (fun x => d2 1 f x • P1) from rfl,
      iteratedFDeriv_add_apply hcd0.contDiffAt hcd1.contDiffAt]
    have hb0 : ‖iteratedFDeriv ℝ m (fun x => d2 0 f x • P0) q‖ ≤ C0 :=
      (hsmul0 _ _ (hd0.1.of_le (by exact_mod_cast hm))).trans
        ((mul_le_mul_of_nonneg_left hP0 (norm_nonneg _)).trans (by simpa using hC0 q))
    have hb1 : ‖iteratedFDeriv ℝ m (fun x => d2 1 f x • P1) q‖ ≤ C1 :=
      (hsmul0 _ _ (hd1.1.of_le (by exact_mod_cast hm))).trans
        ((mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)).trans (by simpa using hC1 q))
    exact (norm_add_le _ _).trans (add_le_add hb0 hb1)

private lemma posMag_generators_boundedContDiff {ε ω : ℝ} (hε : 0 ≤ ε) :
    ∀ n : ℕ,
      IsBoundedContDiff n (fun q : R2 => 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) ∧
      IsBoundedContDiff n (fun q : R2 => q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) ∧
      IsBoundedContDiff n (fun q : R2 => q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) ∧
      IsBoundedContDiff n (fun q : R2 => Real.exp (-2 * hypConfFactor ε q)) ∧
      IsBoundedContDiff n (fun q : R2 => Real.sin (ω * q 0)) ∧
      IsBoundedContDiff n (fun q : R2 => Real.cos (ω * q 0)) := by
  let u : R2 → ℝ := fun q => 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)
  let vx : R2 → ℝ := fun q => q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2)
  let vy : R2 → ℝ := fun q => q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)
  let E : R2 → ℝ := fun q => Real.exp (-2 * hypConfFactor ε q)
  let S : R2 → ℝ := fun q => Real.sin (ω * q 0)
  let C : R2 → ℝ := fun q => Real.cos (ω * q 0)
  have hq0 : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hq1 : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hrad : ContDiff ℝ ⊤ (fun q : R2 => 1 + (q 0) ^ 2 + (q 1) ^ 2) :=
    (contDiff_const.add (hq0.pow 2)).add (hq1.pow 2)
  have hrad_pos : ∀ q : R2, 0 < 1 + (q 0) ^ 2 + (q 1) ^ 2 := fun q => by positivity
  have hu_cd : ContDiff ℝ ⊤ u := contDiff_const.div hrad fun q => (hrad_pos q).ne'
  have hvx_cd : ContDiff ℝ ⊤ vx := hq0.div hrad fun q => (hrad_pos q).ne'
  have hvy_cd : ContDiff ℝ ⊤ vy := hq1.div hrad fun q => (hrad_pos q).ne'
  have hE_cd : ContDiff ℝ ⊤ E := (contDiff_const.mul (hypConfFactor_contDiff ε)).exp
  have hS_cd : ContDiff ℝ ⊤ S := Real.contDiff_sin.comp (contDiff_const.mul hq0)
  have hC_cd : ContDiff ℝ ⊤ C := Real.contDiff_cos.comp (contDiff_const.mul hq0)
  have hu_b : ∀ q : R2, |u q| ≤ 1 := fun q => by
    dsimp only [u]; rw [abs_of_pos (div_pos zero_lt_one (hrad_pos q))]
    exact (div_le_one (hrad_pos q)).mpr (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])
  have hvx_b : ∀ q : R2, |vx q| ≤ 1 / 2 := fun q => by
    dsimp only [vx]; rw [abs_div, abs_of_pos (hrad_pos q), div_le_iff₀ (hrad_pos q)]
    have h1 : (|q 0| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : |q 0| ^ 2 = (q 0) ^ 2 := sq_abs (q 0)
    nlinarith [sq_nonneg (q 1)]
  have hvy_b : ∀ q : R2, |vy q| ≤ 1 / 2 := fun q => by
    dsimp only [vy]; rw [abs_div, abs_of_pos (hrad_pos q), div_le_iff₀ (hrad_pos q)]
    have h1 : (|q 1| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : |q 1| ^ 2 = (q 1) ^ 2 := sq_abs (q 1)
    nlinarith [sq_nonneg (q 0)]
  have hE_b : ∀ q : R2, |E q| ≤ 1 := fun q => by
    dsimp only [E]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hμ : 0 ≤ hypConfFactor ε q := mul_nonneg hε
      (Real.log_nonneg (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]))
    linarith
  have hd2_line : ∀ (f : R2 → ℝ) (j : Fin 2) (q : R2) (v : ℝ), ContDiff ℝ ⊤ f →
      HasDerivAt (fun t : ℝ => f (q + t • e2 j)) v 0 → d2 j f q = v := by
    intro f j q v hf hv
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 j) (e2 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 j)).const_add q
    have hfd := (hf.differentiable (by simp) (q + (0 : ℝ) • e2 j)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => f (q + t • e2 j)) (d2 j f q) 0 := by
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    exact h1.unique hv
  have hdu0 : d2 0 u = fun q => -2 * (u q * vx q) := funext fun q => by
    refine hd2_line u 0 q _ hu_cd ?_
    have hfun : (fun t : ℝ => u (q + t • e2 0)) =
        fun t => 1 / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [u, e2]
    rw [hfun]
    have hxt : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have h := ((hxt.pow 2).const_add 1).add_const ((q 1) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, u, vx]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdu1 : d2 1 u = fun q => -2 * (u q * vy q) := funext fun q => by
    refine hd2_line u 1 q _ hu_cd ?_
    have hfun : (fun t : ℝ => u (q + t • e2 1)) =
        fun t => 1 / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [u, e2]
    rw [hfun]
    have hyt : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have h := (hyt.pow 2).const_add (1 + (q 0) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, u, vy]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdvx0 : d2 0 vx = fun q => u q + (-2) * (vx q * vx q) := funext fun q => by
    refine hd2_line vx 0 q _ hvx_cd ?_
    have hfun : (fun t : ℝ => vx (q + t • e2 0)) =
        fun t => (q 0 + t) / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [vx, e2]
    rw [hfun]
    have hxt : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have h := ((hxt.pow 2).const_add 1).add_const ((q 1) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := hxt.div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, u, vx]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdvx1 : d2 1 vx = fun q => -2 * (vx q * vy q) := funext fun q => by
    refine hd2_line vx 1 q _ hvx_cd ?_
    have hfun : (fun t : ℝ => vx (q + t • e2 1)) =
        fun t => q 0 / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [vx, e2]
    rw [hfun]
    have hyt : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have h := (hyt.pow 2).const_add (1 + (q 0) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := (hasDerivAt_const (0 : ℝ) (q 0)).div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, vx, vy]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdvy0 : d2 0 vy = fun q => -2 * (vx q * vy q) := funext fun q => by
    refine hd2_line vy 0 q _ hvy_cd ?_
    have hfun : (fun t : ℝ => vy (q + t • e2 0)) =
        fun t => q 1 / (1 + (q 0 + t) ^ 2 + (q 1) ^ 2) := by
      funext t; simp [vy, e2]
    rw [hfun]
    have hxt : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0 + t) ^ 2 + (q 1) ^ 2) (2 * q 0) 0 := by
      have h := ((hxt.pow 2).const_add 1).add_const ((q 1) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := (hasDerivAt_const (0 : ℝ) (q 1)).div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, vx, vy]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdvy1 : d2 1 vy = fun q => u q + (-2) * (vy q * vy q) := funext fun q => by
    refine hd2_line vy 1 q _ hvy_cd ?_
    have hfun : (fun t : ℝ => vy (q + t • e2 1)) =
        fun t => (q 1 + t) / (1 + (q 0) ^ 2 + (q 1 + t) ^ 2) := by
      funext t; simp [vy, e2]
    rw [hfun]
    have hyt : HasDerivAt (fun t : ℝ => q 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 1)
    have hden : HasDerivAt (fun t : ℝ => 1 + (q 0) ^ 2 + (q 1 + t) ^ 2) (2 * q 1) 0 := by
      have h := (hyt.pow 2).const_add (1 + (q 0) ^ 2)
      exact h.congr_deriv (by simp only [add_zero]; ring)
    have h := hyt.div hden (by simpa using (hrad_pos q).ne')
    refine h.congr_deriv ?_; simp only [add_zero, u, vy]
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := (hrad_pos q).ne'
    field_simp [hs]; ring
  have hdE0 : d2 0 E = fun q => (-4 * ε) * (vx q * E q) := funext fun q => by
    refine hd2_line E 0 q _ hE_cd ?_
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
    have hμ0 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 0))
        (d2 0 (hypConfFactor ε) q) 0 := by
      have hfd := ((hypConfFactor_contDiff ε).differentiable (by simp)
        (q + (0 : ℝ) • e2 0)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have h := (hμ0.const_mul (-2)).exp
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, E, vx, d2_hypConfFactor_0]; ring
  have hdE1 : d2 1 E = fun q => (-4 * ε) * (vy q * E q) := funext fun q => by
    refine hd2_line E 1 q _ hE_cd ?_
    have hline : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
    have hμ1 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 1))
        (d2 1 (hypConfFactor ε) q) 0 := by
      have hfd := ((hypConfFactor_contDiff ε).differentiable (by simp)
        (q + (0 : ℝ) • e2 1)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have h := (hμ1.const_mul (-2)).exp
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, E, vy, d2_hypConfFactor_1]; ring
  have hdS0 : d2 0 S = fun q => ω * C q := funext fun q => by
    refine hd2_line S 0 q _ hS_cd ?_
    have hfun : (fun t : ℝ => S (q + t • e2 0)) = fun t => Real.sin (ω * (q 0 + t)) := by
      funext t; simp [S, e2]
    rw [hfun]
    have hxt : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have h := (Real.hasDerivAt_sin (ω * (q 0 + 0))).comp 0 (hxt.const_mul ω)
    refine h.congr_deriv ?_; simp only [add_zero, C]; ring
  have hdS1 : d2 1 S = fun _ => 0 := funext fun q => by
    refine hd2_line S 1 q _ hS_cd ?_
    have hfun : (fun t : ℝ => S (q + t • e2 1)) = fun _ => S q := by
      funext t; simp [S, e2]
    rw [hfun]; exact hasDerivAt_const 0 (S q)
  have hdC0 : d2 0 C = fun q => (-ω) * S q := funext fun q => by
    refine hd2_line C 0 q _ hC_cd ?_
    have hfun : (fun t : ℝ => C (q + t • e2 0)) = fun t => Real.cos (ω * (q 0 + t)) := by
      funext t; simp [C, e2]
    rw [hfun]
    have hxt : HasDerivAt (fun t : ℝ => q 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q 0)
    have h := (Real.hasDerivAt_cos (ω * (q 0 + 0))).comp 0 (hxt.const_mul ω)
    refine h.congr_deriv ?_; simp only [add_zero, S]; ring
  have hdC1 : d2 1 C = fun _ => 0 := funext fun q => by
    refine hd2_line C 1 q _ hC_cd ?_
    have hfun : (fun t : ℝ => C (q + t • e2 1)) = fun _ => C q := by
      funext t; simp [C, e2]
    rw [hfun]; exact hasDerivAt_const 0 (C q)
  intro n
  induction n with
  | zero =>
    refine ⟨⟨hu_cd.of_le le_top, fun k hk => ?_⟩, ⟨hvx_cd.of_le le_top, fun k hk => ?_⟩,
      ⟨hvy_cd.of_le le_top, fun k hk => ?_⟩, ⟨hE_cd.of_le le_top, fun k hk => ?_⟩,
      ⟨hS_cd.of_le le_top, fun k hk => ?_⟩, ⟨hC_cd.of_le le_top, fun k hk => ?_⟩⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1, fun q => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hu_b q⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1 / 2, fun q => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hvx_b q⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1 / 2, fun q => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hvy_b q⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1, fun q => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hE_b q⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1, fun q => by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
    · cases Nat.le_zero.mp hk
      exact ⟨1, fun q => by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩
  | succ m ih =>
    obtain ⟨ihu, ihvx, ihvy, ihE, ihS, ihC⟩ := ih
    have hzero : IsBoundedContDiff m (fun _ : R2 => (0 : ℝ)) := by
      simpa using isBoundedContDiff_R2_const_mul (0 : ℝ) ihu
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isBoundedContDiff_R2_succ ⟨1, hu_b⟩ (hu_cd.of_le le_top)
        (by rw [hdu0]
            exact isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihu ihvx))
        (by rw [hdu1]
            exact isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihu ihvy))
    · exact isBoundedContDiff_R2_succ ⟨1 / 2, hvx_b⟩ (hvx_cd.of_le le_top)
        (by
          rw [hdvx0]
          exact isBoundedContDiff_R2_add ihu
            (isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihvx ihvx)))
        (by
          rw [hdvx1]
          exact isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihvx ihvy))
    · exact isBoundedContDiff_R2_succ ⟨1 / 2, hvy_b⟩ (hvy_cd.of_le le_top)
        (by
          rw [hdvy0]
          exact isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihvx ihvy))
        (by
          rw [hdvy1]
          exact isBoundedContDiff_R2_add ihu
            (isBoundedContDiff_R2_const_mul (-2) (isBoundedContDiff_R2_mul ihvy ihvy)))
    · exact isBoundedContDiff_R2_succ ⟨1, hE_b⟩ (hE_cd.of_le le_top)
        (by
          rw [hdE0]
          exact isBoundedContDiff_R2_const_mul (-4 * ε) (isBoundedContDiff_R2_mul ihvx ihE))
        (by
          rw [hdE1]
          exact isBoundedContDiff_R2_const_mul (-4 * ε) (isBoundedContDiff_R2_mul ihvy ihE))
    · exact isBoundedContDiff_R2_succ ⟨1, fun q => Real.abs_sin_le_one _⟩ (hS_cd.of_le le_top)
        (by rw [hdS0]; exact isBoundedContDiff_R2_const_mul ω ihC)
        (by rw [hdS1]; exact hzero)
    · exact isBoundedContDiff_R2_succ ⟨1, fun q => Real.abs_cos_le_one _⟩ (hC_cd.of_le le_top)
        (by rw [hdC0]; exact isBoundedContDiff_R2_const_mul (-ω) ihS)
        (by rw [hdC1]; exact hzero)

lemma posMagField_isBoundedContDiff {ε A ω : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    IsBoundedContDiff n (posMagField ε A ω) := by
  obtain ⟨hu, hvx, _, hE, hS, hC⟩ := posMag_generators_boundedContDiff (ω := ω) hε n
  have hu2 := isBoundedContDiff_R2_mul hu hu
  have ht1 := isBoundedContDiff_R2_const_mul (A * ω) (isBoundedContDiff_R2_mul hS hu2)
  have ht2 := isBoundedContDiff_R2_const_mul (4 * A)
    (isBoundedContDiff_R2_mul hC (isBoundedContDiff_R2_mul hvx hu2))
  have hprod := isBoundedContDiff_R2_mul hE (isBoundedContDiff_R2_add ht1 ht2)
  have heq : posMagField ε A ω = fun q =>
      Real.exp (-2 * hypConfFactor ε q) *
        (A * ω * (Real.sin (ω * q 0) * ((1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) *
          (1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)))) +
        4 * A * (Real.cos (ω * q 0) * ((q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) *
          ((1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)) * (1 / (1 + (q 0) ^ 2 + (q 1) ^ 2)))))) := by
    funext q; unfold posMagField
    have hs : 1 + (q 0) ^ 2 + (q 1) ^ 2 ≠ 0 := by positivity
    field_simp [hs]
  rw [heq]; exact hprod

lemma posMagField_isBoundedContDiff_vec {ε A ω : ℝ} (hε : 0 ≤ ε) :
    IsBoundedContDiff 3 (fun p : R3 => mk3 0 0 (posMagField ε A ω (xy2 p))) := by
  have h2 := posMagField_isBoundedContDiff (A := A) (ω := ω) hε 3
  set Lxy : R3 →L[ℝ] R2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (e2 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).smulRight (e2 1)
  have hLxy : (Lxy : R3 → R2) = xy2 := by
    funext p; ext j; fin_cases j <;> simp [Lxy, xy2, mk2, e2]
  have hcomp : IsBoundedContDiff 3 (fun p : R3 => posMagField ε A ω (xy2 p)) := by
    rw [← hLxy]; exact isBoundedContDiff_comp_clm_right Lxy h2
  set Lemb : ℝ →L[ℝ] R3 := (1 : ℝ →L[ℝ] ℝ).smulRight (b3 2)
  have hfun : (fun p : R3 => mk3 0 0 (posMagField ε A ω (xy2 p))) =
      Lemb ∘ (fun p : R3 => posMagField ε A ω (xy2 p)) := by
    funext p; ext j; fin_cases j <;> simp [Lemb, mk3, b3]
  rw [hfun]
  refine ⟨Lemb.contDiff.comp hcomp.1, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hcomp.2 k hk
  refine ⟨‖Lemb‖ * C, fun p => ?_⟩
  rw [Lemb.iteratedFDeriv_comp_left (hcomp.1.of_le (by exact_mod_cast hk)).contDiffAt le_rfl]
  exact (Lemb.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC p) (norm_nonneg Lemb))

private lemma isMagConvexSquare_of_strict_tangency {a : ℝ} (_ha : 0 < a) {μ lam : R2 → ℝ}
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField μ lam))
    (hx_crit : ∀ (p : R3) (s : ℝ), deriv (fun τ => (magGeodesicFlow2D hM hKLip τ p) 0) s = 0 →
      (a ≤ (magGeodesicFlow2D hM hKLip s p) 0 →
        ∃ d, 0 < d ∧ HasDerivAt (fun τ => deriv (fun u => (magGeodesicFlow2D hM hKLip u p) 0) τ)
          d s) ∧
      ((magGeodesicFlow2D hM hKLip s p) 0 ≤ -a →
        ∃ d, d < 0 ∧ HasDerivAt (fun τ => deriv (fun u => (magGeodesicFlow2D hM hKLip u p) 0) τ)
          d s))
    (hy_crit : ∀ (p : R3) (s : ℝ), deriv (fun τ => (magGeodesicFlow2D hM hKLip τ p) 1) s = 0 →
      (a ≤ (magGeodesicFlow2D hM hKLip s p) 1 →
        ∃ d, 0 < d ∧ HasDerivAt (fun τ => deriv (fun u => (magGeodesicFlow2D hM hKLip u p) 1) τ)
          d s) ∧
      ((magGeodesicFlow2D hM hKLip s p) 1 ≤ -a →
        ∃ d, d < 0 ∧ HasDerivAt (fun τ => deriv (fun u => (magGeodesicFlow2D hM hKLip u p) 1) τ)
          d s)) :
    IsMagConvexSquare a hM hKLip := by
  have h1d : ∀ (f : ℝ → ℝ) (t₁ t₂ t : ℝ), t₁ ≤ t → t ≤ t₂ → |f t₁| < a → |f t₂| < a →
      (∀ s, DifferentiableAt ℝ f s) →
      (∀ s, deriv f s = 0 →
        (a ≤ f s → ∃ d, 0 < d ∧ HasDerivAt (deriv f) d s) ∧
        (f s ≤ -a → ∃ d, d < 0 ∧ HasDerivAt (deriv f) d s)) →
      |f t| < a := by
    intro f t₁ t₂ t ht1 ht2 hf1 hf2 hfd hcrit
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
      have hderiv0 : deriv f s₀ = 0 := hloc_min.hasDerivAt_eq_zero (hfd s₀).hasDerivAt
      obtain ⟨d, hd_neg, hdd⟩ := (hcrit s₀ hderiv0).2 hfs₀_le
      have hev_neg : ∀ᶠ s in 𝓝[>] s₀, deriv f s < 0 := by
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
      have hderiv0 : deriv f s₀ = 0 := hloc_max.hasDerivAt_eq_zero (hfd s₀).hasDerivAt
      obtain ⟨d, hd_pos, hdd⟩ := (hcrit s₀ hderiv0).1 hfs₀_ge
      have hev_pos : ∀ᶠ s in 𝓝[>] s₀, 0 < deriv f s := by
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
  intro p t₁ t₂ t ht1 ht2 h10 h11 h20 h21
  have hdx : ∀ s, DifferentiableAt ℝ (fun τ => (magGeodesicFlow2D hM hKLip τ p) 0) s := fun s =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hKLip p s)).differentiableAt
  have hdy : ∀ s, DifferentiableAt ℝ (fun τ => (magGeodesicFlow2D hM hKLip τ p) 1) s := fun s =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (odeGlobalFlow_hasDerivAt hM hKLip p s)).differentiableAt
  have hxy0 : ∀ s, xy2 (magGeodesicFlow2D hM hKLip s p) 0 = (magGeodesicFlow2D hM hKLip s p) 0 :=
    fun s => by simp [xy2, mk2]
  have hxy1 : ∀ s, xy2 (magGeodesicFlow2D hM hKLip s p) 1 = (magGeodesicFlow2D hM hKLip s p) 1 :=
    fun s => by simp [xy2, mk2]
  rw [hxy0, hxy1]
  rw [hxy0] at h10 h20; rw [hxy1] at h11 h21
  exact ⟨h1d _ t₁ t₂ t ht1 ht2 h10 h20 hdx (hx_crit p),
    h1d _ t₁ t₂ t ht1 ht2 h11 h21 hdy (hy_crit p)⟩

/-- Generalization of strict magnetic convexity & uniform escape to ANY smooth magnetic field `lam`
dominated by `|lam q| ≤ c / (1 + r²)²` on the hyperbolic background `hypConfFactor ε`. -/
theorem magDom_convex_square {ε c a : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (ha : 0 < a)
    (hc_nn : 0 ≤ c) (hc : c < 2 * ε * a) {lam : R2 → ℝ}
    (hlam_dom : ∀ q : R2, |lam q| ≤ c / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor ε) lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField (hypConfFactor ε) lam)) :
    IsMagConvexSquare a hM hKLip := by
  have hexp_le : ∀ q : R2, Real.exp (hypConfFactor ε q) ≤ 1 + (q 0) ^ 2 + (q 1) ^ 2 := fun q => by
    unfold hypConfFactor
    set r2 := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr_ge : 1 ≤ r2 := by dsimp only [r2]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    have hlog_nn : 0 ≤ Real.log r2 := Real.log_nonneg hr_ge
    calc Real.exp (ε * Real.log r2)
        ≤ Real.exp (1 * Real.log r2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = r2 := by rw [one_mul, Real.exp_log (by linarith)]
  have hpert : ∀ q : R2, ∀ w : ℝ, |w| ≤ 1 →
      |Real.exp (hypConfFactor ε q) * lam q * w| ≤ c / (1 + (q 0) ^ 2 + (q 1) ^ 2) :=
    fun q w hw => by
      set r2 := 1 + (q 0) ^ 2 + (q 1) ^ 2
      have hr_pos : 0 < r2 := by dsimp only [r2]; positivity
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (hypConfFactor ε q) * |lam q| * |w|
          ≤ r2 * (c / r2 ^ 2) * 1 :=
            mul_le_mul (mul_le_mul (hexp_le q) (hlam_dom q) (abs_nonneg _) hr_pos.le) hw
              (abs_nonneg _) (mul_nonneg hr_pos.le (div_nonneg hc_nn (pow_nonneg hr_pos.le 2)))
        _ = c / r2 := by field_simp [hr_pos.ne']
  refine isMagConvexSquare_of_strict_tangency ha hM hKLip (fun p s hxs => ?_) (fun p s hys => ?_)
  · set γ := fun τ => magGeodesicFlow2D hM hKLip τ p
    set x := fun τ => (γ τ) 0
    set θ := fun τ => (γ τ) 2
    have hxd := fun τ => (magGeodesicFlow2D_hasDerivAt_coords hM hKLip p τ).1
    have hθd := fun τ => (magGeodesicFlow2D_hasDerivAt_coords hM hKLip p τ).2
    have hcos0 : Real.cos (θ s) = 0 := by
      have h0 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s) = 0 := by
        have hderiv : deriv x s = Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s) := by
          have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :
            R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
            s (odeGlobalFlow_hasDerivAt hM hKLip p s)
          have h1 : HasDerivAt x (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) s := by
            simpa [Function.comp_def, x, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
          exact h1.deriv
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hsin2 : Real.sin (θ s) ^ 2 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (θ s)]
    have hdd : HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.cos (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          (d2 0 (hypConfFactor ε) (xy2 (γ s)) -
            Real.exp (hypConfFactor ε (xy2 (γ s))) * lam (xy2 (γ s)) * Real.sin (θ s))) s := by
      have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
          (mk2 (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) s := hxd s
      have hμ_d : HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
          (d2 0 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) +
            d2 1 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) s := by
        have hcomp :=
          ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
          s hxy_d
        refine hcomp.congr_deriv ?_
        have hmk : mk2 (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) =
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1 := by
          ext j; fin_cases j <;> simp [mk2, e2]
        rw [hmk, map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
      have hprod := (hμ_d.neg.exp).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s))
      refine hprod.congr_deriv ?_
      have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          Real.exp (-hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          Real.exp (hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      change Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          -(d2 0 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) +
            d2 1 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) *
          Real.cos (θ s) +
        Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          (-Real.sin (θ s) *
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
                (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
                  d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s)) +
              lam (xy2 (γ s)))) = _
      rw [hcos0]; simp only [mul_zero, add_zero, zero_add]
      linear_combination d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) ^ 2 * hexp2 +
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 0 (hypConfFactor ε) (xy2 (γ s)) *
          hsin2 + (lam (xy2 (γ s)) * Real.sin (θ s)) * hexp1
    have hderiv_eq : (fun τ => deriv x τ) =
        fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.cos (θ τ) := funext fun τ => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        τ (odeGlobalFlow_hasDerivAt hM hKLip p τ)
      exact (by simpa [Function.comp_def, x, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3]
        using hd : HasDerivAt x _ τ).deriv
    rw [← hderiv_eq, d2_hypConfFactor_0] at hdd
    set q := xy2 (γ s)
    set r2 := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
    have hpb := abs_le.mp (hpert q (Real.sin (θ s)) (Real.abs_sin_le_one (θ s)))
    have hq0 : q 0 = x s := by simp [q, xy2, mk2, x]
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · refine mul_pos (Real.exp_pos _) ?_
      have hnum : c < 2 * ε * q 0 := by rw [hq0]; nlinarith
      have hdiv : c / r2 < 2 * ε * q 0 / r2 := div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.2]
    · refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      have hnum : 2 * ε * q 0 < -c := by rw [hq0]; nlinarith
      have hdiv : 2 * ε * q 0 / r2 < -(c / r2) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.1]
  · set γ := fun τ => magGeodesicFlow2D hM hKLip τ p
    set y := fun τ => (γ τ) 1
    set θ := fun τ => (γ τ) 2
    have hxd := fun τ => (magGeodesicFlow2D_hasDerivAt_coords hM hKLip p τ).1
    have hθd := fun τ => (magGeodesicFlow2D_hasDerivAt_coords hM hKLip p τ).2
    have hsin0 : Real.sin (θ s) = 0 := by
      have h0 : Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s) = 0 := by
        have hderiv : deriv y s = Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s) := by
          have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :
            R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
            s (odeGlobalFlow_hasDerivAt hM hKLip p s)
          have h1 : HasDerivAt y (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) s := by
            simpa [Function.comp_def, y, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3] using hd
          exact h1.deriv
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hcos2 : Real.cos (θ s) ^ 2 = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (θ s)]
    have hdd : HasDerivAt (fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.sin (θ τ))
        (Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          (d2 1 (hypConfFactor ε) (xy2 (γ s)) +
            Real.exp (hypConfFactor ε (xy2 (γ s))) * lam (xy2 (γ s)) * Real.cos (θ s))) s := by
      have hxy_d : HasDerivAt (fun τ => xy2 (γ τ))
          (mk2 (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) s := hxd s
      have hμ_d : HasDerivAt (fun τ => hypConfFactor ε (xy2 (γ τ)))
          (d2 0 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) +
            d2 1 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) s := by
        have hcomp :=
          ((hypConfFactor_contDiff ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
          s hxy_d
        refine hcomp.congr_deriv ?_
        have hmk : mk2 (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s))
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) =
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) • e2 0 +
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s)) • e2 1 := by
          ext j; fin_cases j <;> simp [mk2, e2]
        rw [hmk, map_add, map_smul, map_smul]; unfold d2; simp only [smul_eq_mul]; ring
      have hprod := (hμ_d.neg.exp).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s))
      refine hprod.congr_deriv ?_
      have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          Real.exp (-hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          Real.exp (hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      change Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          -(d2 0 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.cos (θ s)) +
            d2 1 (hypConfFactor ε) (xy2 (γ s)) *
              (Real.exp (-hypConfFactor ε (xy2 (γ s))) * Real.sin (θ s))) *
          Real.sin (θ s) +
        Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          (Real.cos (θ s) *
            (Real.exp (-hypConfFactor ε (xy2 (γ s))) *
                (-d2 0 (hypConfFactor ε) (xy2 (γ s)) * Real.sin (θ s) +
                  d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s)) +
              lam (xy2 (γ s)))) = _
      rw [hsin0]; simp only [mul_zero, add_zero, zero_add]
      linear_combination d2 1 (hypConfFactor ε) (xy2 (γ s)) * Real.cos (θ s) ^ 2 * hexp2 +
        Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) * d2 1 (hypConfFactor ε) (xy2 (γ s)) *
          hcos2 - (lam (xy2 (γ s)) * Real.cos (θ s)) * hexp1
    have hderiv_eq : (fun τ => deriv y τ) =
        fun τ => Real.exp (-hypConfFactor ε (xy2 (γ τ))) * Real.sin (θ τ) := funext fun τ => by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        τ (odeGlobalFlow_hasDerivAt hM hKLip p τ)
      exact (by simpa [Function.comp_def, y, γ, θ, magGeodesicFlow2D, magGeodesicVecField, mk3]
        using hd : HasDerivAt y _ τ).deriv
    rw [← hderiv_eq, d2_hypConfFactor_1] at hdd
    set q := xy2 (γ s)
    set r2 := 1 + (q 0) ^ 2 + (q 1) ^ 2
    have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
    have hpb := abs_le.mp (hpert q (Real.cos (θ s)) (Real.abs_cos_le_one (θ s)))
    have hq1 : q 1 = y s := by simp [q, xy2, mk2, y]
    refine ⟨fun hge => ⟨_, ?_, hdd⟩, fun hle => ⟨_, ?_, hdd⟩⟩
    · refine mul_pos (Real.exp_pos _) ?_
      have hnum : c < 2 * ε * q 1 := by rw [hq1]; nlinarith
      have hdiv : c / r2 < 2 * ε * q 1 / r2 := div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.1]
    · refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      have hnum : 2 * ε * q 1 < -c := by rw [hq1]; nlinarith
      have hdiv : 2 * ε * q 1 / r2 < -(c / r2) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right hnum hr2_pos
      linarith [hpb.2]

private lemma magDom_Rdd_alg (E ε x y c_th s_th lam : ℝ) (h1 : 1 + (x ^ 2 + y ^ 2) ≠ 0)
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
  rw [hden]; field_simp [h1]
  linear_combination E ^ 2 * (1 + (x ^ 2 + y ^ 2)) * hsc

private lemma magDom_Rdd_lower_bound {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    (hc_nn : 0 ≤ c) (hc_half : c ≤ 1 / 2) {lam : R2 → ℝ}
    (hlam_dom : ∀ q : R2, |lam q| ≤ c / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2)
    {x y th : ℝ} (hxL : |x| ≤ L) (hyL : |y| ≤ L) :
    (1 / 4) * Real.exp (-(2 * ε * Real.log (1 + 2 * L ^ 2))) ≤
      Real.exp (-2 * hypConfFactor ε (mk2 x y)) *
        (1 + 2 * ε / (1 + (x ^ 2 + y ^ 2)) *
          ((-x * Real.sin th + y * Real.cos th) ^ 2 - (x * Real.cos th + y * Real.sin th) ^ 2) +
          Real.exp (hypConfFactor ε (mk2 x y)) * lam (mk2 x y) *
            (-x * Real.sin th + y * Real.cos th)) := by
  set r2 : ℝ := x ^ 2 + y ^ 2
  set u_par : ℝ := x * Real.cos th + y * Real.sin th
  set u_perp : ℝ := -x * Real.sin th + y * Real.cos th
  have hr_nn : 0 ≤ r2 := by dsimp only [r2]; positivity
  have hpos_r : 0 < 1 + r2 := by linarith
  have hlag : u_par ^ 2 + u_perp ^ 2 = r2 := by
    dsimp only [r2, u_par, u_perp]
    linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq th
  have hbrack1 : 1 / 2 ≤ 1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) := by
    have h1' : -r2 ≤ u_perp ^ 2 - u_par ^ 2 := by linarith [sq_nonneg u_perp]
    have h2 : 2 * ε * r2 / (1 + r2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos_r]
      have h2e : 2 * ε ≤ 1 / 2 := by linarith
      calc 2 * ε * r2 ≤ (1 / 2) * r2 := mul_le_mul_of_nonneg_right h2e hr_nn
        _ ≤ (1 / 2) * (1 + r2) := by linarith
    have h3 : 2 * ε / (1 + r2) * (-r2) ≤ 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have h4 : 2 * ε / (1 + r2) * (-r2) = -(2 * ε * r2 / (1 + r2)) := by ring
    linarith
  have hmag_pert : |Real.exp (hypConfFactor ε (mk2 x y)) * lam (mk2 x y) * u_perp| ≤ 1 / 4 := by
    have hup : |u_perp| ≤ (1 + r2) / 2 := by
      have hsq : u_perp ^ 2 ≤ r2 := by linarith [sq_nonneg u_par]
      have hlin : r2 ≤ ((1 + r2) / 2) ^ 2 := by nlinarith [sq_nonneg (r2 - 1)]
      exact abs_le_of_sq_le_sq (hsq.trans hlin) (by linarith)
    have heq_r2 : 1 + (mk2 x y 0) ^ 2 + (mk2 x y 1) ^ 2 = 1 + r2 := by
      simp [mk2, r2]; ring
    have he_le : Real.exp (hypConfFactor ε (mk2 x y)) ≤ 1 + r2 := by
      unfold hypConfFactor; rw [heq_r2]
      have hlog_nn : 0 ≤ Real.log (1 + r2) := Real.log_nonneg (by linarith)
      calc Real.exp (ε * Real.log (1 + r2))
          ≤ Real.exp (1 * Real.log (1 + r2)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = 1 + r2 := by rw [one_mul, Real.exp_log hpos_r]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdom := hlam_dom (mk2 x y); rw [heq_r2] at hdom
    calc Real.exp (hypConfFactor ε (mk2 x y)) * |lam (mk2 x y)| * |u_perp|
        ≤ (1 + r2) * (c / (1 + r2) ^ 2) * ((1 + r2) / 2) :=
          mul_le_mul (mul_le_mul he_le hdom (abs_nonneg _) hpos_r.le) hup
            (abs_nonneg _) (by positivity)
      _ = c / 2 := by field_simp [hpos_r.ne']
      _ ≤ 1 / 4 := by linarith
  have hmag_ge := (abs_le.mp hmag_pert).1
  have hr2_le : r2 ≤ 2 * L ^ 2 := by
    have h1' : x ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hxL)
    have h2' : y ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hL]; exact hyL)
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
            Real.exp (hypConfFactor ε (mk2 x y)) * lam (mk2 x y) * u_perp) :=
        mul_le_mul_of_nonneg_left (by linarith [hbrack1, hmag_ge]) (Real.exp_pos _).le

/-- Generalization of uniform magnetic escape time to dominated fields `|lam| ≤ c/(1+r²)²`. -/
theorem magDom_uniform_escape {ε L c : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) (hL : 0 < L)
    (hc_nn : 0 ≤ c) (hc_half : c ≤ 1 / 2) (hc_conv : c < ε * L) {lam : R2 → ℝ}
    (hlam_dom : ∀ q : R2, |lam q| ≤ c / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2)
    {M K : ℝ≥0} (hM : ∀ p, ‖magGeodesicVecField (hypConfFactor ε) lam p‖ ≤ M)
    (hKLip : LipschitzWith K (magGeodesicVecField (hypConfFactor ε) lam)) :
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
      have hca : c < 2 * ε * a := by nlinarith
      have hconv_a := magDom_convex_square hε hε_le (hL.trans ha) hc_nn hca hlam_dom hM hKLip
      have h0x : |xy2 (magGeodesicFlow2D hM hKLip 0 p) 0| < a := by
        rw [magGeodesicFlow2D, odeGlobalFlow_zero]; exact hp0.trans_lt ha
      have h0y : |xy2 (magGeodesicFlow2D hM hKLip 0 p) 1| < a := by
        rw [magGeodesicFlow2D, odeGlobalFlow_zero]; exact hp1.trans_lt ha
      have htx : |xy2 (magGeodesicFlow2D hM hKLip t p) 0| < a := hin0.trans (by linarith)
      have hty : |xy2 (magGeodesicFlow2D hM hKLip t p) 1| < a := hin1.trans (by linarith)
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs; exact hconv_a p 0 t s hs.1 hs.2 h0x h0y htx hty
      · rw [uIcc_of_ge ht0] at hs; exact hconv_a p t 0 s hs.1 hs.2 htx hty h0x h0y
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
      lam (xy2 (γ s))) s := fun s => by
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
          Real.exp (hypConfFactor ε (xy2 (γ s))) * lam (xy2 (γ s)) * u_perp) ∧
        HasDerivAt R' d s := by
      refine ⟨_, rfl, h1.congr_deriv ?_⟩
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
      rw [d2_hypConfFactor_0, d2_hypConfFactor_1]
      have hq0 : xy2 (γ s) 0 = x s := by simp [xy2, mk2, x]
      have hq1 : xy2 (γ s) 1 = y s := by simp [xy2, mk2, y]
      rw [hq0, hq1]
      have hexp2 : Real.exp (-hypConfFactor ε (xy2 (γ s))) *
          Real.exp (-hypConfFactor ε (xy2 (γ s))) =
          Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp1 : Real.exp (-2 * hypConfFactor ε (xy2 (γ s))) *
          Real.exp (hypConfFactor ε (xy2 (γ s))) = Real.exp (-hypConfFactor ε (xy2 (γ s))) := by
        rw [← Real.exp_add]; congr 1; ring
      have halg := magDom_Rdd_alg (Real.exp (-hypConfFactor ε (xy2 (γ s)))) ε
        (x s) (y s) (Real.cos (θ s)) (Real.sin (θ s)) (lam (xy2 (γ s)))
        (by dsimp only [x, y]; positivity) (Real.cos_sq_add_sin_sq (θ s))
      rw [halg]
      linear_combination (1 + 2 * ε / (1 + r2) * (u_perp ^ 2 - u_par ^ 2)) * hexp2 -
        (lam (xy2 (γ s)) * u_perp) * hexp1
    obtain ⟨d, hd_eq, hd_has⟩ := hval
    refine ⟨d, ?_, hd_has⟩
    rw [hd_eq]
    obtain ⟨hxL, hyL⟩ := hstay s hs
    have hxy_eq : xy2 (γ s) = mk2 (x s) (y s) := by ext j; fin_cases j <;> simp [xy2, mk2, x, y]
    rw [hxy_eq]
    exact magDom_Rdd_lower_bound hε hε_le hL hc_nn hc_half hlam_dom hxL hyL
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
    have h := hg_conv.2 left_mem_uIcc right_mem_uIcc (by norm_num : (0 : ℝ) ≤ 1 / 2)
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

/-- Explicit partial derivatives of `posMagField ε A ω` on `ℝ²`. -/
lemma d2_posMagField_0 {ε A ω : ℝ} (hε : 0 ≤ ε) (q : R2) :
    d2 0 (posMagField ε A ω) q =
      (-4 * ε * (q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2))) * posMagField ε A ω q +
      Real.exp (-2 * hypConfFactor ε q) *
        (A * ω ^ 2 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 -
          8 * A * ω * q 0 * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 +
          4 * A * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3 -
          24 * A * (q 0) ^ 2 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 4) := by
  set x := q 0; set y := q 1; set s := 1 + x ^ 2 + y ^ 2
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hcd := (posMagField_isBoundedContDiff (A := A) (ω := ω) hε 1).1
  have hline : HasDerivAt (fun t : ℝ => q + t • e2 0) (e2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add q
  have hd_lhs : HasDerivAt (fun t : ℝ => posMagField ε A ω (q + t • e2 0))
      (d2 0 (posMagField ε A ω) q) 0 := by
    have hfd := (hcd.differentiable (by norm_num) (q + (0 : ℝ) • e2 0)).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
  have hxt : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hst : HasDerivAt (fun t : ℝ => 1 + (x + t) ^ 2 + y ^ 2) (2 * x) 0 := by
    have h := ((hxt.pow 2).const_add 1).add_const (y ^ 2)
    exact h.congr_deriv (by simp only [add_zero]; ring)
  have hEt : HasDerivAt (fun t : ℝ => Real.exp (-2 * hypConfFactor ε (q + t • e2 0)))
      (-4 * ε * (x / s) * Real.exp (-2 * hypConfFactor ε q)) 0 := by
    have hμ0 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 0))
        (d2 0 (hypConfFactor ε) q) 0 := by
      have hfd := ((hypConfFactor_contDiff ε).differentiable (by simp)
        (q + (0 : ℝ) • e2 0)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have h := (hμ0.const_mul (-2)).exp
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, d2_hypConfFactor_0, x, y, s]; ring
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (ω * (x + t))) (ω * Real.cos (ω * x)) 0 := by
    have h := (Real.hasDerivAt_sin (ω * (x + 0))).comp 0 (hxt.const_mul ω)
    exact h.congr_deriv (by simp only [add_zero]; ring)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (ω * (x + t))) (-ω * Real.sin (ω * x)) 0 := by
    have h := (Real.hasDerivAt_cos (ω * (x + 0))).comp 0 (hxt.const_mul ω)
    exact h.congr_deriv (by simp only [add_zero]; ring)
  have hs2 : HasDerivAt (fun t : ℝ => (1 + (x + t) ^ 2 + y ^ 2) ^ 2) (4 * x * s) 0 := by
    have h := hst.pow 2; exact h.congr_deriv (by simp only [add_zero, s]; ring)
  have hs3 : HasDerivAt (fun t : ℝ => (1 + (x + t) ^ 2 + y ^ 2) ^ 3) (6 * x * s ^ 2) 0 := by
    have h := hst.pow 3; exact h.congr_deriv (by simp only [add_zero, s]; ring)
  have ht1 := (hsin.const_mul (A * ω)).div hs2 (by simpa [s] using pow_ne_zero 2 hs_ne)
  have ht2 := ((hxt.const_mul (4 * A)).mul hcos).div hs3 (by simpa [s] using pow_ne_zero 3 hs_ne)
  have hprod := hEt.mul (ht1.add ht2)
  have hfun : (fun t : ℝ => posMagField ε A ω (q + t • e2 0)) =
      fun t => Real.exp (-2 * hypConfFactor ε (q + t • e2 0)) *
        (A * ω * Real.sin (ω * (x + t)) / (1 + (x + t) ^ 2 + y ^ 2) ^ 2 +
          4 * A * (x + t) * Real.cos (ω * (x + t)) / (1 + (x + t) ^ 2 + y ^ 2) ^ 3) := by
    funext t; simp [posMagField, x, y, e2]
  rw [hfun] at hd_lhs
  rw [hd_lhs.unique hprod]
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.div_apply, Pi.mul_apply, posMagField]
  have h1 : 1 + (q 0) ^ 2 + (q 1) ^ 2 = s := rfl
  have hx0 : q 0 = x := rfl
  rw [h1, hx0]; field_simp [hs_ne]; ring

lemma d2_posMagField_1 {ε A ω : ℝ} (hε : 0 ≤ ε) (q : R2) :
    d2 1 (posMagField ε A ω) q =
      (-4 * ε * (q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2))) * posMagField ε A ω q +
      Real.exp (-2 * hypConfFactor ε q) *
        (-(4 * A * ω * q 1 * Real.sin (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 3) -
          24 * A * q 0 * q 1 * Real.cos (ω * q 0) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 4) := by
  set x := q 0; set y := q 1; set s := 1 + x ^ 2 + y ^ 2
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hcd := (posMagField_isBoundedContDiff (A := A) (ω := ω) hε 1).1
  have hline : HasDerivAt (fun t : ℝ => q + t • e2 1) (e2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add q
  have hd_lhs : HasDerivAt (fun t : ℝ => posMagField ε A ω (q + t • e2 1))
      (d2 1 (posMagField ε A ω) q) 0 := by
    have hfd := (hcd.differentiable (by norm_num) (q + (0 : ℝ) • e2 1)).hasFDerivAt
    simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
  have hyt : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add y
  have hst : HasDerivAt (fun t : ℝ => 1 + x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
    have h := (hyt.pow 2).const_add (1 + x ^ 2)
    exact h.congr_deriv (by simp only [add_zero]; ring)
  have hEt : HasDerivAt (fun t : ℝ => Real.exp (-2 * hypConfFactor ε (q + t • e2 1)))
      (-4 * ε * (y / s) * Real.exp (-2 * hypConfFactor ε q)) 0 := by
    have hμ1 : HasDerivAt (fun t : ℝ => hypConfFactor ε (q + t • e2 1))
        (d2 1 (hypConfFactor ε) q) 0 := by
      have hfd := ((hypConfFactor_contDiff ε).differentiable (by simp)
        (q + (0 : ℝ) • e2 1)).hasFDerivAt
      simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
    have h := (hμ1.const_mul (-2)).exp
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, d2_hypConfFactor_1, x, y, s]; ring
  have hs2 : HasDerivAt (fun t : ℝ => (1 + x ^ 2 + (y + t) ^ 2) ^ 2) (4 * y * s) 0 := by
    have h := hst.pow 2; exact h.congr_deriv (by simp only [add_zero, s]; ring)
  have hs3 : HasDerivAt (fun t : ℝ => (1 + x ^ 2 + (y + t) ^ 2) ^ 3) (6 * y * s ^ 2) 0 := by
    have h := hst.pow 3; exact h.congr_deriv (by simp only [add_zero, s]; ring)
  have ht1 := (hasDerivAt_const (0 : ℝ) (A * ω * Real.sin (ω * x))).div hs2
    (by simpa [s] using pow_ne_zero 2 hs_ne)
  have ht2 := (hasDerivAt_const (0 : ℝ) (4 * A * x * Real.cos (ω * x))).div hs3
    (by simpa [s] using pow_ne_zero 3 hs_ne)
  have hprod := hEt.mul (ht1.add ht2)
  have hfun : (fun t : ℝ => posMagField ε A ω (q + t • e2 1)) =
      fun t => Real.exp (-2 * hypConfFactor ε (q + t • e2 1)) *
        (A * ω * Real.sin (ω * x) / (1 + x ^ 2 + (y + t) ^ 2) ^ 2 +
          4 * A * x * Real.cos (ω * x) / (1 + x ^ 2 + (y + t) ^ 2) ^ 3) := by
    funext t; simp [posMagField, x, y, e2]
  rw [hfun] at hd_lhs
  rw [hd_lhs.unique hprod]
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.div_apply, posMagField]
  field_simp [hs_ne]; ring

/-- Helper: `vfXperp μ (fun z => lam (xy2 z)) p` equals `e^{-μ}(-sin θ ∂_x lam + cos θ ∂_y lam)`. -/
private lemma vfXperp_lift_eq {μ lam : R2 → ℝ} (hlam : ContDiff ℝ 1 lam) (p : R3) :
    vfXperp μ (fun z => lam (xy2 z)) p =
      Real.exp (-μ (xy2 p)) *
        (-Real.sin (p 2) * d2 0 lam (xy2 p) + Real.cos (p 2) * d2 1 lam (xy2 p)) := by
  have hd_lift : ∀ j : Fin 3, dR j (fun z => lam (xy2 z)) p =
      if j = 0 then d2 0 lam (xy2 p) else if j = 1 then d2 1 lam (xy2 p) else 0 := by
    intro j
    have hfd := (hlam.differentiable (by norm_num) (xy2 p)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => p + t • b3 j) (b3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add p
    have h1 : HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 j)))
        (dR j (fun z => lam (xy2 z)) p) 0 := by
      have hc := (hlam.comp (contDiff_xy2.of_le le_top)).differentiable (by norm_num)
        (p + (0 : ℝ) • b3 j)
      simpa [Function.comp_def, dR] using hc.hasFDerivAt.comp_hasDerivAt 0 hline
    fin_cases j
    · change dR 0 (fun z => lam (xy2 z)) p = d2 0 lam (xy2 p)
      change HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 0)))
        (dR 0 (fun z => lam (xy2 z)) p) 0 at h1
      have hxy : (fun t : ℝ => lam (xy2 (p + t • b3 0))) =
          fun t => lam (xy2 p + t • e2 0) := by
        funext t; congr 1; ext k; fin_cases k <;> simp [xy2, mk2, b3, e2]
      have h2 : HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 0))) (d2 0 lam (xy2 p)) 0 := by
        rw [hxy]
        have hl : HasDerivAt (fun t : ℝ => xy2 p + t • e2 0) (e2 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 0)).const_add (xy2 p)
        have hfd0 : HasFDerivAt lam (fderiv ℝ lam (xy2 p)) (xy2 p + (0 : ℝ) • e2 0) := by
          simpa using hfd
        simpa [Function.comp_def, d2] using hfd0.comp_hasDerivAt 0 hl
      exact h1.unique h2
    · change dR 1 (fun z => lam (xy2 z)) p = d2 1 lam (xy2 p)
      change HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 1)))
        (dR 1 (fun z => lam (xy2 z)) p) 0 at h1
      have hxy : (fun t : ℝ => lam (xy2 (p + t • b3 1))) =
          fun t => lam (xy2 p + t • e2 1) := by
        funext t; congr 1; ext k; fin_cases k <;> simp [xy2, mk2, b3, e2]
      have h2 : HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 1))) (d2 1 lam (xy2 p)) 0 := by
        rw [hxy]
        have hl : HasDerivAt (fun t : ℝ => xy2 p + t • e2 1) (e2 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 1)).const_add (xy2 p)
        have hfd1 : HasFDerivAt lam (fderiv ℝ lam (xy2 p)) (xy2 p + (0 : ℝ) • e2 1) := by
          simpa using hfd
        simpa [Function.comp_def, d2] using hfd1.comp_hasDerivAt 0 hl
      exact h1.unique h2
    · change dR 2 (fun z => lam (xy2 z)) p = 0
      change HasDerivAt (fun t : ℝ => lam (xy2 (p + t • b3 2)))
        (dR 2 (fun z => lam (xy2 z)) p) 0 at h1
      have hxy : (fun t : ℝ => lam (xy2 (p + t • b3 2))) = fun _ => lam (xy2 p) := by
        funext t; congr 1; ext k; fin_cases k <;> simp [xy2, mk2, b3]
      rw [hxy] at h1
      exact h1.unique (hasDerivAt_const 0 (lam (xy2 p)))
  unfold vfXperp
  rw [hd_lift 0, hd_lift 1, hd_lift 2]; simp

/-- **Concrete Strictly Positive Magnetic Curvature Witness (`K_mag(0, 0, π/2) = +3/1250 > 0`):**
Exhibits the explicit `C^∞` magnetic system `(μ = hypConfFactor (1/500),
λ = posMagField (1/500) (1/10000) 10)` on `Q₁ = [-1/2, 1/2]²` satisfying ALL of:
1. **Strictly positive curvature at `(0, 0, π/2)`:** `magCurv2D μ λ (mk3 0 0 (π/2)) = 3/1250 > 0`!
2. **Non-trivial magnetic field:** `λ (mk2 (π/20) 0) ≠ 0`, curl `e^{-2μ}(∂_y 0 - ∂_x α₁) = λ`!
3. **Uniform upper curvature bound:** `magCurv2D μ λ p ≤ 9 / 500` everywhere on `ℝ³`!
4. **Sub-threshold escape time:** `T ≤ 7`, so `(9 / 500) * T² ≤ 441 / 500 < 1`!
5. **All flow, `IsBoundedContDiff 3`, strict magnetic convexity, and uniform escape hypotheses** of
   `magnetic_xray_injective_positive_curv_2D` &
   `magBoundaryAction_deformation_rigidity_positive_curv_2D`! -/
theorem concrete_positive_mag_curv_witness :
    let ε : ℝ := 1 / 500
    let A : ℝ := 1 / 10000
    let ω : ℝ := 10
    let μ : R2 → ℝ := hypConfFactor ε
    let lam : R2 → ℝ := posMagField ε A ω
    let T : ℝ := Real.sqrt
      (32 * (1 : ℝ) ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * (1 : ℝ) ^ 2))) + 1
    (0 < magCurv2D μ lam (mk3 0 0 (Real.pi / 2))) ∧
    (lam (mk2 (Real.pi / 20) 0) ≠ 0) ∧
    (∀ q : R2, lam q = Real.exp (-2 * μ q) *
      (d2 1 (fun _ : R2 => (0 : ℝ)) q - d2 0 (posMagPot1 A ω) q)) ∧
    ((9 / 500 : ℝ) * T ^ 2 < 1) ∧
    (∀ p : R3, magCurv2D μ lam p ≤ 9 / 500) ∧
    ∃ (M K : ℝ≥0) (hM : ∀ p, ‖magGeodesicVecField μ lam p‖ ≤ M)
      (hKLip : LipschitzWith K (magGeodesicVecField μ lam)),
      IsBoundedContDiff 3 (magGeodesicVecField μ lam) ∧
      IsMagConvexSquare ((1 : ℝ) / 2) hM hKLip ∧
      HasUniformMagEscapeTime 1 T hM hKLip := by
  dsimp only
  set ε : ℝ := 1 / 500
  set A : ℝ := 1 / 10000
  set ω : ℝ := 10
  set μ : R2 → ℝ := hypConfFactor ε
  set lam : R2 → ℝ := posMagField ε A ω
  set T : ℝ := Real.sqrt
    (32 * (1 : ℝ) ^ 2 * Real.exp (2 * ε * Real.log (1 + 2 * (1 : ℝ) ^ 2))) + 1
  have hε : 0 < ε := by norm_num [ε]
  have hlam_cd1 : ContDiff ℝ 1 lam := (posMagField_isBoundedContDiff hε.le 1).1
  refine ⟨?_, ?_, fun q => (posMagPot_curl_eq_posMagField ε A ω q).symm, ?_, ?_, ?_⟩
  · -- (1) Strictly positive `K_mag` at `(0, 0, π/2)`: `K_mag = -4/500 + 13/1250 = +3/1250 > 0`!
    unfold magCurv2D
    rw [vfXperp_lift_eq hlam_cd1]
    have hxy0 : xy2 (mk3 0 0 (Real.pi / 2)) = mk2 0 0 := by
      ext j; fin_cases j <;> simp [xy2, mk2, mk3]
    have hth : mk3 0 0 (Real.pi / 2) 2 = Real.pi / 2 := by simp [mk3]
    rw [hxy0, hth, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hμ0 : μ (mk2 0 0) = 0 := by unfold μ hypConfFactor; simp [mk2]
    have hlam0 : lam (mk2 0 0) = 0 := by unfold lam posMagField; simp [mk2]
    have hd0 : d2 0 lam (mk2 0 0) = 13 / 1250 := by
      rw [d2_posMagField_0 hε.le (mk2 0 0)]
      have hq0 : mk2 0 0 0 = 0 := by simp [mk2]
      have hq1 : mk2 0 0 1 = 0 := by simp [mk2]
      have hlam0' : posMagField ε A ω (mk2 0 0) = 0 := hlam0
      rw [hq0, hq1, hlam0']
      have hμ0' : hypConfFactor ε (mk2 0 0) = 0 := hμ0
      rw [hμ0']; simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]
      norm_num [A, ω]
    have hKg0 : gaussCurv2D μ (mk2 0 0) = -4 * ε := by
      have hline2 : ∀ j : Fin 2, d2 j (d2 j μ) (mk2 0 0) = 2 * ε := by
        intro j
        have hline : HasDerivAt (fun t : ℝ => mk2 0 0 + t • e2 j) (e2 j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e2 j)).const_add (mk2 0 0)
        have hd_cd : ContDiff ℝ ⊤ (d2 j μ) := by
          fin_cases j
          · change ContDiff ℝ ⊤ (d2 0 μ)
            have : d2 0 μ = fun q => 2 * ε * q 0 / (1 + (q 0) ^ 2 + (q 1) ^ 2) :=
              funext (d2_hypConfFactor_0 ε)
            rw [this]
            have hq0 : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            have hq1 : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            exact (contDiff_const.mul hq0).div ((contDiff_const.add (hq0.pow 2)).add (hq1.pow 2))
              fun q => by positivity
          · change ContDiff ℝ ⊤ (d2 1 μ)
            have : d2 1 μ = fun q => 2 * ε * q 1 / (1 + (q 0) ^ 2 + (q 1) ^ 2) :=
              funext (d2_hypConfFactor_1 ε)
            rw [this]
            have hq0 : ContDiff ℝ ⊤ (fun q : R2 => q 0) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            have hq1 : ContDiff ℝ ⊤ (fun q : R2 => q 1) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
            exact (contDiff_const.mul hq1).div ((contDiff_const.add (hq0.pow 2)).add (hq1.pow 2))
              fun q => by positivity
        have h1 : HasDerivAt (fun t : ℝ => d2 j μ (mk2 0 0 + t • e2 j))
            (d2 j (d2 j μ) (mk2 0 0)) 0 := by
          have hfd := (hd_cd.differentiable (by simp) (mk2 0 0 + (0 : ℝ) • e2 j)).hasFDerivAt
          simpa [Function.comp_def, d2] using hfd.comp_hasDerivAt 0 hline
        have hfun : (fun t : ℝ => d2 j μ (mk2 0 0 + t • e2 j)) =
            fun t => 2 * ε * t / (1 + t ^ 2) := by
          funext t; fin_cases j
          · change d2 0 (hypConfFactor ε) (mk2 0 0 + t • e2 0) = _
            rw [d2_hypConfFactor_0]; simp [mk2, e2]
          · change d2 1 (hypConfFactor ε) (mk2 0 0 + t • e2 1) = _
            rw [d2_hypConfFactor_1]; simp [mk2, e2]
        rw [hfun] at h1
        have h2 : HasDerivAt (fun t : ℝ => 2 * ε * t / (1 + t ^ 2)) (2 * ε) 0 := by
          have hnum := (hasDerivAt_id (0 : ℝ)).const_mul (2 * ε)
          have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
            have h := ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ)
            exact h.congr_deriv (by simp only [id_eq]; ring)
          have h := hnum.div hden (by norm_num)
          exact h.congr_deriv (by simp only [id_eq]; ring)
        exact h1.unique h2
      unfold gaussCurv2D
      rw [hμ0, hline2 0, hline2 1]; simp only [mul_zero, Real.exp_zero]; ring
    rw [hKg0, hμ0, hlam0, hd0]; norm_num [ε]
  · -- (2) Non-trivial magnetic field at `(π / 20, 0)`:
    unfold lam posMagField
    have hq0 : mk2 (Real.pi / 20) 0 0 = Real.pi / 20 := by simp [mk2]
    have hq1 : mk2 (Real.pi / 20) 0 1 = 0 := by simp [mk2]
    rw [hq0, hq1]
    have harg : ω * (Real.pi / 20) = Real.pi / 2 := by dsimp only [ω]; ring
    rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hpos : 0 < Real.exp (-2 * hypConfFactor ε (mk2 (Real.pi / 20) 0)) *
        (A * ω * 1 / (1 + (Real.pi / 20) ^ 2 + 0 ^ 2) ^ 2 +
          4 * A * (Real.pi / 20) * 0 / (1 + (Real.pi / 20) ^ 2 + 0 ^ 2) ^ 3) := by
      refine mul_pos (Real.exp_pos _) ?_
      simp only [mul_one, mul_zero, zero_div, add_zero]
      exact div_pos (by norm_num [A, ω]) (pow_pos (by positivity) 2)
    exact hpos.ne'
  · -- (3) Sub-threshold escape time `(9 / 500) * T² < 1`:
    set val : ℝ := 2 * ε * Real.log (1 + 2 * (1 : ℝ) ^ 2)
    have hx_le : val ≤ 1 / 125 := by
      have hlog : Real.log (1 + 2 * (1 : ℝ) ^ 2) ≤ 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 2 * (1 : ℝ) ^ 2)
        linarith
      have hεv : 2 * ε = 1 / 250 := by norm_num [ε]
      have hmul : (1 / 250 : ℝ) * Real.log (1 + 2 * (1 : ℝ) ^ 2) ≤ (1 / 250 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      dsimp only [val]; rw [hεv]; linarith
    have hexp_le : Real.exp val ≤ 9 / 8 := by
      have hneg := Real.add_one_le_exp (-val)
      have h89 : (8 / 9 : ℝ) ≤ Real.exp (-val) := by linarith
      rw [Real.exp_neg] at h89
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 9) h89
      rw [inv_inv] at hinv; linarith
    have hT_le : T ≤ 7 := by
      dsimp only [T]
      have hmul36 : 32 * (1 : ℝ) ^ 2 * Real.exp val ≤ 36 := by linarith
      have hsq : Real.sqrt (32 * (1 : ℝ) ^ 2 * Real.exp val) ≤ 6 := by
        calc Real.sqrt (32 * (1 : ℝ) ^ 2 * Real.exp val)
            ≤ Real.sqrt 36 := Real.sqrt_le_sqrt hmul36
          _ = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
    have hT2 : T ^ 2 ≤ 49 := by nlinarith
    linarith
  · -- (4) Global upper bound `magCurv2D μ lam p ≤ 9 / 500`:
    intro p
    unfold magCurv2D
    rw [vfXperp_lift_eq hlam_cd1]
    set q := xy2 p
    set x := q 0; set y := q 1; set s := 1 + x ^ 2 + y ^ 2
    have hs_ge1 : 1 ≤ s := by dsimp only [s]; nlinarith [sq_nonneg x, sq_nonneg y]
    have hs_pos : 0 < s := by linarith
    have hKg_neg : gaussCurv2D μ q < 0 := gaussCurv2D_hypConfFactor_neg hε q
    have hμ_nn : 0 ≤ μ q := mul_nonneg hε.le (Real.log_nonneg hs_ge1)
    have hE1_le : Real.exp (-μ q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hE2_le : Real.exp (-2 * hypConfFactor ε q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx_le : |x| / s ≤ 1 / 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : (|x| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
      dsimp only [s]; nlinarith [sq_nonneg y]
    have hy_le : |y| / s ≤ 1 / 2 := by
      rw [div_le_iff₀ hs_pos]
      have h1 : (|y| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
      dsimp only [s]; nlinarith [sq_nonneg x]
    have hlam_b : |lam q| ≤ 12 / 10000 := by
      have h1 := abs_posMagField_le (A := A) (ω := ω) hε.le q
      have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs_ge1
      have hdiv : (|A| * (|ω| + 2)) / s ^ 2 ≤ |A| * (|ω| + 2) :=
        div_le_self (by positivity) hs2
      have hval : |A| * (|ω| + 2) = 12 / 10000 := by
        rw [abs_of_pos (by norm_num [A] : (0 : ℝ) < A),
          abs_of_pos (by norm_num [ω] : (0 : ℝ) < ω)]; norm_num [A, ω]
      linarith
    have hd0_b : |d2 0 lam q| ≤ 151 / 10000 := by
      rw [d2_posMagField_0 hε.le q]
      have hterm1 : |(-4 * ε * (x / s)) * lam q| ≤ 1 / 10000 := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos hε, abs_div, abs_of_pos hs_pos]
        have h1 : 4 * ε * (|x| / s) ≤ 2 * ε := by linarith
        have h2 : 4 * ε * (|x| / s) * |lam q| ≤ (2 * ε) * (12 / 10000) :=
          mul_le_mul h1 hlam_b (abs_nonneg _) (by positivity)
        norm_num [ε] at h2 ⊢; linarith
      have htA : |A * ω ^ 2 * Real.cos (ω * x) / s ^ 2| ≤ 100 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 2), abs_mul, abs_mul,
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A),
          abs_of_pos (by norm_num [ω] : (0 : ℝ) < ω ^ 2)]
        have h1 : A * ω ^ 2 * |Real.cos (ω * x)| ≤ A * ω ^ 2 :=
          mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        have h2 : A * ω ^ 2 * |Real.cos (ω * x)| / s ^ 2 ≤ A * ω ^ 2 :=
          (div_le_self (by positivity) (one_le_pow₀ hs_ge1)).trans'
            (div_le_div_of_nonneg_right h1 (pow_nonneg hs_pos.le 2))
        norm_num [A, ω] at h2 ⊢; exact h2
      have htB : |8 * A * ω * x * Real.sin (ω * x) / s ^ 3| ≤ 40 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 3), abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A),
          abs_of_pos (by norm_num [ω] : (0 : ℝ) < ω)]
        have h1 : 8 * A * ω * |x| * |Real.sin (ω * x)| / s ^ 3 ≤
            8 * A * ω * (|x| / s) / s ^ 2 := by
          have heq : 8 * A * ω * |x| * |Real.sin (ω * x)| / s ^ 3 =
              (8 * A * ω * (|x| / s) / s ^ 2) * |Real.sin (ω * x)| := by
            field_simp [hs_pos.ne']
          rw [heq]; exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        have h2 : 8 * A * ω * (|x| / s) / s ^ 2 ≤ 8 * A * ω * (1 / 2) :=
          (div_le_self (by positivity) (one_le_pow₀ hs_ge1)).trans'
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx_le (by positivity)) (pow_nonneg hs_pos.le 2))
        norm_num [A, ω] at h2 ⊢; linarith
      have htC : |4 * A * Real.cos (ω * x) / s ^ 3| ≤ 4 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 3), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A)]
        have h1 : 4 * A * |Real.cos (ω * x)| / s ^ 3 ≤ 4 * A :=
          (div_le_self (by positivity) (one_le_pow₀ hs_ge1)).trans'
            (div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
              (pow_nonneg hs_pos.le 3))
        norm_num [A] at h1 ⊢; exact h1
      have htD : |24 * A * x ^ 2 * Real.cos (ω * x) / s ^ 4| ≤ 6 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 4), abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A), abs_pow]
        have hx_nn : 0 ≤ |x| / s := div_nonneg (abs_nonneg x) hs_pos.le
        have hx2 : (|x| / s) ^ 2 ≤ 1 / 4 := by nlinarith
        have heq : 24 * A * |x| ^ 2 * |Real.cos (ω * x)| / s ^ 4 =
            (24 * A * (|x| / s) ^ 2 / s ^ 2) * |Real.cos (ω * x)| := by
          field_simp [hs_pos.ne']
        rw [heq]
        have h1 : (24 * A * (|x| / s) ^ 2 / s ^ 2) * |Real.cos (ω * x)| ≤
            24 * A * (1 / 4) := by
          calc (24 * A * (|x| / s) ^ 2 / s ^ 2) * |Real.cos (ω * x)|
              ≤ 24 * A * (|x| / s) ^ 2 / s ^ 2 :=
                mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            _ ≤ 24 * A * (|x| / s) ^ 2 := div_le_self (by positivity) (one_le_pow₀ hs_ge1)
            _ ≤ 24 * A * (1 / 4) := mul_le_mul_of_nonneg_left hx2 (by positivity)
        norm_num [A] at h1 ⊢; exact h1
      have hterm2 : |Real.exp (-2 * hypConfFactor ε q) *
          (A * ω ^ 2 * Real.cos (ω * x) / s ^ 2 - 8 * A * ω * x * Real.sin (ω * x) / s ^ 3 +
            4 * A * Real.cos (ω * x) / s ^ 3 - 24 * A * x ^ 2 * Real.cos (ω * x) / s ^ 4)| ≤
          150 / 10000 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsum : |A * ω ^ 2 * Real.cos (ω * x) / s ^ 2 -
            8 * A * ω * x * Real.sin (ω * x) / s ^ 3 +
            4 * A * Real.cos (ω * x) / s ^ 3 - 24 * A * x ^ 2 * Real.cos (ω * x) / s ^ 4| ≤
            150 / 10000 := by
          have h1 := abs_sub (A * ω ^ 2 * Real.cos (ω * x) / s ^ 2 -
              8 * A * ω * x * Real.sin (ω * x) / s ^ 3 + 4 * A * Real.cos (ω * x) / s ^ 3)
              (24 * A * x ^ 2 * Real.cos (ω * x) / s ^ 4)
          have h2 := abs_add_le (A * ω ^ 2 * Real.cos (ω * x) / s ^ 2 -
              8 * A * ω * x * Real.sin (ω * x) / s ^ 3) (4 * A * Real.cos (ω * x) / s ^ 3)
          have h3 := abs_sub (A * ω ^ 2 * Real.cos (ω * x) / s ^ 2)
              (8 * A * ω * x * Real.sin (ω * x) / s ^ 3)
          linarith
        calc Real.exp (-2 * hypConfFactor ε q) * _ ≤ 1 * (150 / 10000) :=
              mul_le_mul hE2_le hsum (abs_nonneg _) (by norm_num)
          _ = 150 / 10000 := one_mul _
      exact (abs_add_le _ _).trans (by linarith)
    have hd1_b : |d2 1 lam q| ≤ 27 / 10000 := by
      rw [d2_posMagField_1 hε.le q]
      have hterm1 : |(-4 * ε * (y / s)) * lam q| ≤ 1 / 10000 := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos hε, abs_div, abs_of_pos hs_pos]
        have h1 : 4 * ε * (|y| / s) ≤ 2 * ε := by linarith
        have h2 : 4 * ε * (|y| / s) * |lam q| ≤ (2 * ε) * (12 / 10000) :=
          mul_le_mul h1 hlam_b (abs_nonneg _) (by positivity)
        norm_num [ε] at h2 ⊢; linarith
      have htA : |4 * A * ω * y * Real.sin (ω * x) / s ^ 3| ≤ 20 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 3), abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A),
          abs_of_pos (by norm_num [ω] : (0 : ℝ) < ω)]
        have heq : 4 * A * ω * |y| * |Real.sin (ω * x)| / s ^ 3 =
            (4 * A * ω * (|y| / s) / s ^ 2) * |Real.sin (ω * x)| := by
          field_simp [hs_pos.ne']
        rw [heq]
        have h1 : (4 * A * ω * (|y| / s) / s ^ 2) * |Real.sin (ω * x)| ≤ 4 * A * ω * (1 / 2) := by
          calc (4 * A * ω * (|y| / s) / s ^ 2) * |Real.sin (ω * x)|
              ≤ 4 * A * ω * (|y| / s) / s ^ 2 :=
                mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            _ ≤ 4 * A * ω * (|y| / s) := div_le_self (by positivity) (one_le_pow₀ hs_ge1)
            _ ≤ 4 * A * ω * (1 / 2) := mul_le_mul_of_nonneg_left hy_le (by positivity)
        norm_num [A, ω] at h1 ⊢; exact h1
      have htB : |24 * A * x * y * Real.cos (ω * x) / s ^ 4| ≤ 6 / 10000 := by
        rw [abs_div, abs_of_pos (pow_pos hs_pos 4), abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_pos (by norm_num [A] : (0 : ℝ) < A)]
        have hxy : (|x| / s) * (|y| / s) ≤ 1 / 4 := by
          calc (|x| / s) * (|y| / s) ≤ (1 / 2) * (1 / 2) :=
                mul_le_mul hx_le hy_le (by positivity) (by norm_num)
            _ = 1 / 4 := by norm_num
        have heq : 24 * A * |x| * |y| * |Real.cos (ω * x)| / s ^ 4 =
            (24 * A * ((|x| / s) * (|y| / s)) / s ^ 2) * |Real.cos (ω * x)| := by
          field_simp [hs_pos.ne']
        rw [heq]
        have h1 : (24 * A * ((|x| / s) * (|y| / s)) / s ^ 2) * |Real.cos (ω * x)| ≤
            24 * A * (1 / 4) := by
          calc (24 * A * ((|x| / s) * (|y| / s)) / s ^ 2) * |Real.cos (ω * x)|
              ≤ 24 * A * ((|x| / s) * (|y| / s)) / s ^ 2 :=
                mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            _ ≤ 24 * A * ((|x| / s) * (|y| / s)) :=
                div_le_self (by positivity) (one_le_pow₀ hs_ge1)
            _ ≤ 24 * A * (1 / 4) := mul_le_mul_of_nonneg_left hxy (by positivity)
        norm_num [A] at h1 ⊢; exact h1
      have hterm2 : |Real.exp (-2 * hypConfFactor ε q) *
          (-(4 * A * ω * y * Real.sin (ω * x) / s ^ 3) -
            24 * A * x * y * Real.cos (ω * x) / s ^ 4)| ≤ 26 / 10000 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsum : |-(4 * A * ω * y * Real.sin (ω * x) / s ^ 3) -
            24 * A * x * y * Real.cos (ω * x) / s ^ 4| ≤ 26 / 10000 := by
          have h1 := abs_sub (-(4 * A * ω * y * Real.sin (ω * x) / s ^ 3))
            (24 * A * x * y * Real.cos (ω * x) / s ^ 4)
          rw [abs_neg] at h1; linarith
        calc Real.exp (-2 * hypConfFactor ε q) * _ ≤ 1 * (26 / 10000) :=
              mul_le_mul hE2_le hsum (abs_nonneg _) (by norm_num)
          _ = 26 / 10000 := one_mul _
      exact (abs_add_le _ _).trans (by linarith)
    have hgrad : -(Real.exp (-μ q) *
        (-Real.sin (p 2) * d2 0 lam q + Real.cos (p 2) * d2 1 lam q)) ≤ 178 / 10000 := by
      have habs : |Real.exp (-μ q) *
          (-Real.sin (p 2) * d2 0 lam q + Real.cos (p 2) * d2 1 lam q)| ≤ 178 / 10000 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlin : |-Real.sin (p 2) * d2 0 lam q + Real.cos (p 2) * d2 1 lam q| ≤
            178 / 10000 := by
          have h1 := abs_add_le (-Real.sin (p 2) * d2 0 lam q) (Real.cos (p 2) * d2 1 lam q)
          rw [abs_mul, abs_neg, abs_mul] at h1
          have ha1 : |Real.sin (p 2)| * |d2 0 lam q| ≤ 1 * (151 / 10000) :=
            mul_le_mul (Real.abs_sin_le_one _) hd0_b (abs_nonneg _) zero_le_one
          have ha2 : |Real.cos (p 2)| * |d2 1 lam q| ≤ 1 * (27 / 10000) :=
            mul_le_mul (Real.abs_cos_le_one _) hd1_b (abs_nonneg _) zero_le_one
          linarith
        calc Real.exp (-μ q) * _ ≤ 1 * (178 / 10000) :=
              mul_le_mul hE1_le hlin (abs_nonneg _) (by norm_num)
          _ = 178 / 10000 := one_mul _
      linarith [(abs_le.mp habs).1]
    have hsq : lam q ^ 2 ≤ 1 / 10000 := by
      have h1 : lam q ^ 2 = |lam q| ^ 2 := (sq_abs _).symm
      rw [h1]; nlinarith [abs_nonneg (lam q)]
    linarith
  · -- (5) `IsBoundedContDiff 3`, strict magnetic convexity, and uniform escape time:
    obtain ⟨_, _, _, _, hWg, _, _, _⟩ :=
      hypConfFactor_satisfies_flow_hypotheses hε (by norm_num [ε]) (by norm_num : (0 : ℝ) < 1)
    have hWl := posMagField_isBoundedContDiff_vec (A := A) (ω := ω) hε.le
    have hW_bd : IsBoundedContDiff 3 (magGeodesicVecField μ lam) := by
      have hsplit : magGeodesicVecField μ lam =
          geodesicVecField μ + (fun p : R3 => mk3 0 0 (lam (xy2 p))) :=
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
    have hdom : ∀ q : R2, |lam q| ≤ (3 / 2500 : ℝ) / (1 + (q 0) ^ 2 + (q 1) ^ 2) ^ 2 := fun q => by
      have h1 := abs_posMagField_le (ε := ε) (A := A) (ω := ω) hε.le q
      have hval : |A| * (|ω| + 2) = 3 / 2500 := by
        rw [abs_of_pos (by norm_num [A] : (0 : ℝ) < A),
          abs_of_pos (by norm_num [ω] : (0 : ℝ) < ω)]; norm_num [A, ω]
      simpa [hval] using h1
    exact ⟨M, K, hM, hKLip, hW_bd,
      magDom_convex_square hε (by norm_num [ε]) (by norm_num) (by norm_num)
        (by norm_num [ε]) hdom hM hKLip,
      magDom_uniform_escape hε (by norm_num [ε]) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num [ε]) hdom hM hKLip⟩

end PositiveMagCurvWitness

end MathlibExt.Analysis.Scattering.MagneticLensRigidity3D
