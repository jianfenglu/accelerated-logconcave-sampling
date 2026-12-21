import ColdStartV13.VisitHardGibbsForm
import ColdStartV13.VisitHardMarkPrice

namespace ColdStartV13.VisitHardSourceWindow
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMomentumForm
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.GaussianGibbsIBP
open ColdStartV13.OUGradientBudget ColdStartV13.VisitHardMarkPrice
open ColdStartV13.VisitHardGibbsForm ColdStartV13.VisitHardCorrectionWindow
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => X×X
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X

/-- Exact conditional law and momentum Hessian properties. All fields are
instantiated below from physical/interpolated Gaussian regression; there is
no Fubini, mixed-moment or OU-energy assumption in this structure. -/
structure GibbsSection (ρ : Measure X) (Q : X→X→L[ℝ]X) (p : ℝ) : Type _ where
  W : X→ℝ
  smooth : ContDiff ℝ 2 W
  normInt : Integrable (fun z => exp (-W z)) volume
  law : ρ = gibbs W
  q : ∀ z, Q z = toOperator (qCoordinates W z)
  lower : ∀ z y : X, -(2*p)*‖y‖^2 ≤ ‖y‖^2 - fderiv ℝ (fderiv ℝ W) z y y

/-- Literal projection assumption on the upper state and normal Gaussian;
the fderiv measurability is joint in precision and retained variables. -/
structure ProjectedMark {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure X) (κ : Kernel X X) [IsMarkovKernel κ] (c a v : ℝ)
    (F : S→Z) (f : ℝ→S→Z) : Prop where
  highMeas : StronglyMeasurable F
  highL2 : MemLp F 2 (ν ⊗ₘ κ)
  valueMeas : Measurable (fun s : ℝ×S => ‖f s.1 s.2‖^2)
  jacMeas : Measurable (fun s : ℝ×S => jac (fun o => f s.1 (s.2.1,o)) s.2.2)
  fibreCont : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Set.Icc a (a+1)), ∀ᵐ x ∂ν,
    Continuous (fun o => f p (x,o))
  condExp : let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
            let read := fun p (z : Ω) => (z.1,observedPair (ouPrecisionClock c v p) z.2)
            ∀ᵐ p ∂(volume : Measure ℝ).restrict (Set.Icc a (a+1)),
               μ[fun z : Ω => F (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (read p)]
                 =ᵐ[μ] fun z => f p (read p z)

theorem ProjectedMark.paid {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {ν : Measure X} [IsProbabilityMeasure ν] {κ : Kernel X X} [IsMarkovKernel κ]
    {c a v : ℝ} {F : S→Z} {f : ℝ→S→Z} (h : ProjectedMark ν κ c a v F f)
    (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1<v) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p))) :
    let windowMeasure := ((volume : Measure ℝ).restrict (Set.Icc a (a+1))).prod ν
    Integrable (price ρ v f) windowMeasure ∧ (∫ s, price ρ v f s ∂windowMeasure) ≤ (1+4*v+4*v^2)*(∫ z,‖F z‖^2 ∂ν ⊗ₘ κ) :=
  observed_mark_price ν κ F f h.highMeas h.highL2 hc hc' ha hv ρ hLo h.valueMeas h.jacMeas h.fibreCont h.condExp

set_option maxHeartbeats 220000 in
theorem fibre_correction (ρ : Measure X) (Q : X→X→L[ℝ]X) (p v : ℝ) (hp : 10≤p) (hv : p≤v)
    (sc : GibbsSection ρ Q p) (N : Y→L[ℝ]X) (hN : ‖N‖≤1) (f : X→Y) (u : X→X)
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hFi : Integrable (fun o => ‖f o‖^2) ρ) (hFj : Integrable (jac f) ρ)
    (hi : ∀ T∈({fun o => N (f o),u} : Set (X→X)),
        Integrable (fun o => ⟪T o,Q o (T o)⟫_ℝ) ρ ∧
        Integrable (fun o => ‖T o‖^2) ρ ∧ Integrable (jac T) ρ) :
    (∫ o, |⟪N (f o),Q o (u o)⟫_ℝ| ∂ρ) ≤
      √((1+4*v)*(∫ o, ‖f o‖^2 ∂ρ)+∫ o,jac f o ∂ρ)*
      √((1+4*v)*(∫ o, ‖u o‖^2 ∂ρ)+∫ o,jac u o ∂ρ) := by
  let g := fun o => N (f o)
  obtain ⟨W,hW,hZ,hlaw,hq,hl⟩ := sc
  have hNF := hi g (by simp [g])
  have huI := hi u (by simp)
  simp_rw [hq] at hi ⊢
  have he := gibbs_signed_correction ρ W hW hZ hlaw (p:=p) (by linarith) hl g u (N.contDiff.comp hf) hu hi
  have hfac : 0≤1+4*p := by linarith
  have hfv : 1+4*p ≤ 1+4*v := by linarith
  have hnv : (∫ o, ‖g o‖^2 ∂ρ) ≤ ∫ o, ‖f o‖^2 ∂ρ :=
    integral_mono hNF.2.1 hFi (fun o => pow_le_pow_left₀ (norm_nonneg _) ((N.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hN)) 2)
  have hnj := integral_mono hNF.2.2 hFj (jac_contraction N hN f (hf.differentiable (by norm_num)))
  have pf := add_le_add (mul_le_mul hfv hnv (integral_nonneg fun _ => sq_nonneg _) (hfac.trans hfv)) hnj
  have pu := add_le_add (mul_le_mul_of_nonneg_right hfv (integral_nonneg (μ:=ρ) (fun o => sq_nonneg ‖u o‖)))
    (le_refl (∫ o,jac u o ∂ρ))
  exact he.2.trans (mul_le_mul (sqrt_le_sqrt pf) (sqrt_le_sqrt pu) (sqrt_nonneg _) (sqrt_nonneg _))

theorem nonneg_price {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ρ : ℝ→X→Measure X) {v : ℝ} (hv : 0≤1+4*v) (f : ℝ→S→Z) (s : ℝ×X) :
    0≤price ρ v f s := add_nonneg (mul_nonneg hv (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg (fun o : X => jac_nonneg _ o))

theorem roots_budget {C A B F U : ℝ} (hC : 0≤C) (hf : A≤C*F) (hu : B≤C*U) :
    √A*√B ≤ C*√F*√U := by
  refine (mul_le_mul (sqrt_le_sqrt hf) (sqrt_le_sqrt hu) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hC,Real.sqrt_mul hC]
  calc
    _ = (√C)^2*√F*√U := by ring
    _ = _ := by rw [Real.sq_sqrt hC]

set_option maxHeartbeats 750000 in
/-- Appendix B, correction already paid by the actual two high moments.
In particular no separate signed/fibre/precision form price is assumed. -/
theorem source_window_correction (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (c a v : ℝ) (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hv : a+1<v) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (L : ℝ→S→ℝ) (N : X→Y→L[ℝ]X) (hN : ∀ x, ‖N x‖≤1)
    (f : ℝ→S→Y) (Fhi : S→Y) (Uhi : S→X) (hfP : ProjectedMark ν κ c a v Fhi f)
    (huP : ProjectedMark ν κ c a v Uhi (fun p => posScore (L p))) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let π₀ := ζ.prod ν
    let U := fun p x o => posScore (L p) (x,o)
    let Q := fun p x o => momentumBlock (momScore (L p)) (x,o)
    let F := fun p x o => f p (x,o)
    let NF := fun p x o => N x (F p x o)
    let B := fun (s : ℝ×X) => ∫ o, |⟪NF s.1 s.2 o,Q s.1 s.2 o (U s.1 s.2 o)⟫_ℝ| ∂ρ s.1 s.2
    (∀ᵐ s ∂π₀, Nonempty (GibbsSection (ρ s.1 s.2) (Q s.1 s.2) s.1)) →
    (∀ᵐ s ∂π₀, ContDiff ℝ 2 (F s.1 s.2) ∧ ContDiff ℝ 2 (U s.1 s.2) ∧
      Integrable (fun o => ‖F s.1 s.2 o‖^2) (ρ s.1 s.2) ∧ Integrable (jac (F s.1 s.2)) (ρ s.1 s.2) ∧
      ∀ T∈({NF s.1 s.2,U s.1 s.2} : Set (X→X)),
        Integrable (fun o => ⟪T o,Q s.1 s.2 o (T o)⟫_ℝ) (ρ s.1 s.2) ∧
        Integrable (fun o => ‖T o‖^2) (ρ s.1 s.2) ∧ Integrable (jac T) (ρ s.1 s.2)) →
    AEStronglyMeasurable B π₀ →
    Integrable B π₀ ∧ (∫ s, B s ∂π₀) ≤
      (1+4*v+4*v^2)*√(∫ z,‖Fhi z‖^2 ∂ν ⊗ₘ κ)*√(∫ z,‖Uhi z‖^2 ∂ν ⊗ₘ κ) := by
  intro ζ π₀ U Q F NF B hsec hS hM
  let PF := price ρ v f
  let PU := price ρ v (fun p => posScore (L p))
  obtain ⟨hPF,hPFC⟩ := hfP.paid hc hc' ha hv ρ hLo
  obtain ⟨hPU,hPUC⟩ := huP.paid hc hc' ha hv ρ hLo
  have hs₀ : ∀ᵐ s : ℝ×X ∂π₀, 10≤s.1 ∧ s.1≤v :=
    ((Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)).mono
      (fun s hs => ⟨ha.trans hs.1,hs.2.trans hv.le⟩)
  have hnB (s : ℝ×X) : 0 ≤ B s := integral_nonneg fun o => abs_nonneg _
  have hfac : 0≤1+4*v := by linarith
  have hnF : ∀ᵐ s ∂π₀, 0≤PF s := ae_of_all _ (nonneg_price ρ hfac f)
  have hnU : ∀ᵐ s ∂π₀, 0≤PU s := ae_of_all _ (nonneg_price ρ hfac (fun p => posScore (L p)))
  have hpoint : ∀ᵐ s ∂π₀, |B s| ≤ √(PF s)*√(PU s) := by
    filter_upwards [hS,hsec,hs₀] with s h hs hpv
    obtain ⟨hp,hv'⟩ := hpv
    obtain ⟨hf,hu,hFi,hFj,hi⟩ := h
    obtain ⟨sec⟩ := hs
    rw [abs_of_nonneg (hnB s)]
    exact fibre_correction (ρ s.1 s.2) (Q s.1 s.2) s.1 v hp hv' sec (N s.2) (hN s.2)
      (F s.1 s.2) (U s.1 s.2) hf hu hFi hFj hi
  obtain ⟨hBI,hcap⟩ := sqrt_budget π₀ PF PU B hM hPF hPU hnF hnU hpoint
  refine ⟨hBI,?_⟩
  have he : (fun s => |B s|) = B := funext fun s => abs_of_nonneg (hnB s)
  rw [he] at hcap
  have hcst : 0≤1+4*v+4*v^2 := by nlinarith [sq_nonneg v]
  exact hcap.trans (roots_budget hcst hPFC hPUC)

end
end ColdStartV13.VisitHardSourceWindow
#print axioms ColdStartV13.VisitHardSourceWindow.source_window_correction
