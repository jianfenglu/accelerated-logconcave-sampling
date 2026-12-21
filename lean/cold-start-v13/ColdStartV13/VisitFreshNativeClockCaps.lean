import ColdStartV13.VisitFreshFittedCaps
namespace ColdStartV13.VisitFreshNativeClockCaps
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitFreshFittedCaps
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff NNReal
noncomputable section
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (F→L[ℝ]G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (F→L[ℝ]G) := ContinuousLinearMap.toNormedSpace

variable {r : ℝ}
theorem native {B K s d : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (b terminal : Bool) (x : V (Fin d))
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (z : W d) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let p := s*B
    let q := Precision.q B K
    let a := Precision.a B K
    let L := (Precision.bits B K s:ℝ)
    let σ := r*(q^2/2)
    let C := fun n : ℕ=>a*rowBound p q*(16*r)^n*σ/σ^n
    let Φ := clock b terminal F hr hr1 x u
    let dΦ := fun z=>deriv (fun v=>clock b terminal F hr hr1 x v z) u
    ‖fderiv ℝ Φ z‖≤1+3*C 1 ∧ ‖fderiv ℝ (fderiv ℝ Φ) z‖≤18*C 2 ∧
      ‖fderiv ℝ dΦ z‖≤3*velocityScale p q L*C 1 := by
  intro F p q a L σ C Φ dΦ
  let f := rowcap F hr hr1 b terminal x u
  let S : W d→L[ℝ]V (Fin d) := if b then ContinuousLinearMap.snd ℝ _ _ else ContinuousLinearMap.fst ℝ _ _
  have hS : ‖S‖≤1 := by
    cases b
    · exact ContinuousLinearMap.norm_fst_le ℝ (V (Fin d)) (V (Fin d))
    · exact ContinuousLinearMap.norm_snd_le ℝ (V (Fin d)) (V (Fin d))
  have he : Φ=fun v=>S v+f v := by funext v; rw [show Φ v=_ from clock_eq F hr hr1 b terminal x u v];cases b <;> rfl
  have hf : ContDiff ℝ ω f := by
    have hp := (rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode b terminal x hu).1
    change ContDiff ℝ ω Φ at hp
    have h : f=fun v=>Φ v-S v := by funext v; rw [he];change f v=(S v+f v)-S v;abel
    rw [h];exact hp.sub S.contDiff
  have h₁ := caps hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode b terminal x hu z (n:=1) (by decide)
  have h₂ := caps hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode b terminal x hu z (n:=2) (by decide)
  have hh : fderiv ℝ Φ = fun v=>S+fderiv ℝ f v := by
    rw [he];funext v;exact (S.hasFDerivAt.add (hf.differentiable (by simp) v).hasFDerivAt).fderiv
  have hH : ‖fderiv ℝ (fderiv ℝ Φ) z‖=‖iteratedFDeriv ℝ 2 f z‖ := by
    rw [hh,show fderiv ℝ (fun v=>S+fderiv ℝ f v) z=_ from ((hasFDerivAt_const (x:=z) S).add (((hf.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero z).hasFDerivAt)).fderiv,
      zero_add,←norm_iteratedFDeriv_one (fderiv ℝ f),norm_iteratedFDeriv_fderiv]
  constructor
  · rw [hh]
    apply (norm_add_le _ _).trans (add_le_add hS _)
    rw [←norm_iteratedFDeriv_one f]
    exact h₁.1.trans_eq (by change (1:ℕ).factorial*C 1*(3:ℝ)^1 = _;norm_num;ring)
  constructor
  · rw [hH]
    exact h₂.1.trans_eq (by change (2:ℕ).factorial*C 2*(3:ℝ)^2 = _;norm_num [Nat.factorial];ring)
  · rw [←norm_iteratedFDeriv_one dΦ]
    exact h₁.2.trans_eq (by change (1:ℕ).factorial*(velocityScale p q L*C 1)*(3:ℝ)^1 = _;norm_num;ring)
#print axioms native
end
end ColdStartV13.VisitFreshNativeClockCaps
