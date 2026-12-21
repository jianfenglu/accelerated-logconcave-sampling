import ColdStartV13.ClockPathSpareRieszBank
/-! The actual spare derivative and its raw output column are the Riesz data
tested by the same path Hessian. There is one mark slot and precisely one
slot for each input direction of Q, not a trace or an operator-norm bound. -/
namespace ColdStartV13.ClockPathSpareRieszBank
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.GaussianHilbertSchmidt
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.ClockActualAxisMeanPrice
open scoped ENNReal NNReal ContDiff InnerProduct
noncomputable section
variable {I : Type} {Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "N" => Fin (Module.finrank ℝ X)


open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.OuterTableColumns

/-- The ideal scalar time integral, on the very retained marginal and
standardized spare kernel of the actual path-price bracket. -/
def pathAxisBracket (P : Measure X) [SFinite P] (J : X→L[ℝ]Y) (b : ℝ)
    (U : X→ℝ) (a : ℝ) (d : T→ℝ) (x : X) (A' : Y→T→X) (L : ℕ)
    (v : ℝ) (S : (X×X)→ℝ→X) : ℝ≥0∞ :=
  let K := standardizedBayes P J b
  let ρ := (sourceRetainedJoint P J b).fst
  ∫⁻ p, ∫⁻ A, actualAxisBank U a (pathRadius d) v S (pathRead x d A' A) (K A) (b^2)
    (max 10 p) ∂ρ ∂bracketMeasure L

set_option maxHeartbeats 900000 in
theorem actual_axis_in_same_bracket (P : Measure X) [IsProbabilityMeasure P]
    (J : X→L[ℝ]Y) (b : ℝ) (hb : b^2≤1/128) {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (hsmall : a*(pathRadius d)^2≤1) (x : X) (A' : Y→T→X)
    (hA' : ∀ i,Measurable (fun y => A' y i)) (L : ℕ)
    {v : ℝ} (hv : 0<v) (hv1 : v<1) (S : (X×X)→ℝ→X)
    (hS : ∀ q,S q 0=q.2 ∧ ∀ t∈Icc 0 v, HasDerivWithinAt (S q)
      (-(pathRadius d) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (pathRadius d*Real.sqrt (1-t^2)) (q.1+(pathRadius d*t) • S q t)) (Icc 0 v) t) :
    let G := actualPathBracketPair P J b (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1 x A' L
    pathAxisBracket P J b U a d x A' L v S ≤ 2*(G.2+G.1) := by
  classical
  intro G
  let K := standardizedBayes P J b
  let ρ := (sourceRetainedJoint P J b).fst
  let B := pathFrame U a d (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1 x A'
  let Z := fun (p : ℝ) (A : Y) => ∑ i, directionalMarkPrice K (b^2) (adjointFrame B i) p A
  let Q := fun (p : ℝ) (A : Y) => ∑ i, directionalCurvaturePrice K (b^2) (adjointFrame B i) p A
  let : IsMarkovKernel K := standardizedBayes_markov P J (by linarith : b^2<1)
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  have hB : Measurable B := (path_frame_actual_facts hk ha hd hU hsc hLip x₀ hmode x A' hA').1
  have hZ : Measurable (Function.uncurry Z) := Finset.measurable_sum _ (fun i _ =>
    directionalMarkPrice_measurable K (sq_nonneg b) hb (adjoint_frame_measurable B hB i))
  have hZp (p : ℝ) : Measurable (Z p) := by
    let ιp : Y→ℝ×Y := fun A => (p,A)
    have hi : Measurable ιp := measurable_const.prodMk measurable_id
    change Measurable ((Function.uncurry Z) ∘ ιp)
    exact hZ.comp hi
  have hZp' : Measurable (fun p => ∫⁻ A,Z p A ∂ρ) := hZ.lintegral_prod_right'
  change _ ≤ 2*((∫⁻ p, ∫⁻ A, Z p A ∂ρ ∂bracketMeasure L)+(∫⁻ p, ∫⁻ A,Q p A ∂ρ ∂bracketMeasure L))
  rw [←lintegral_add_left hZp',←lintegral_const_mul' _ _ (by norm_num)]
  unfold pathAxisBracket
  apply lintegral_mono
  intro p
  change (∫⁻ A,actualAxisBank U a (pathRadius d) v S (pathRead x d A' A) (K A) (b^2) (max 10 p) ∂ρ) ≤
    2*((∫⁻ A,Z p A ∂ρ)+(∫⁻ A,Q p A ∂ρ))
  rw [←lintegral_add_left (hZp p),←lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro A
  exact actual_axis_same_path_pair K A (sq_nonneg b) hb p hk ha hU hsc hLip x₀ hmode
    d hd hsmall x A' hv hv1 S hS

/-- No extra scalar path on the initial row: `none` contributes exactly zero.
A local row's `some` records the true axis solution at that input radius. -/
structure LocalAxis (U : X→ℝ) (a r : ℝ) where
  gain : ℝ
  pos : 0<gain
  lt_one : gain<1
  small : a*r^2≤1
  flow : (X×X)→ℝ→X
  ode : ∀ q,flow q 0=q.2 ∧ ∀ t∈Icc 0 gain, HasDerivWithinAt (flow q)
    (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
      (r*Real.sqrt (1-t^2)) (q.1+(r*t) • flow q t)) (Icc 0 gain) t

def extraAxisPrice (P : Measure X) [SFinite P] (J : X→L[ℝ]Y) (b : ℝ)
    (U : X→ℝ) (a : ℝ) (d : T→ℝ) (x : X) (A' : Y→T→X) (L : ℕ)
    (ax : Option (LocalAxis U a (pathRadius d))) : ℝ≥0∞ :=
  ax.elim 0 (fun ψ => pathAxisBracket P J b U a d x A' L ψ.gain ψ.flow)

open InformationTheory ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort
open ColdStartV13.ClockActualSurvivalRows ColdStartV13.VisitPrecisionAverage
local notation "γ" => stdGaussian X

def wholeRow (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : X→L[ℝ]Y) (b : ℝ) {U : X→ℝ} {a : ℝ} {d : T→ℝ}
    (hW : ContDiff ℝ 2 (pathPotential U a d)) (A' : X→Y→T→X) (L : ℕ)
    (ax : X→Option (LocalAxis U a (pathRadius d))) : ℝ≥0∞ :=
  ∫⁻ x, let P := Λ.condKernel x
        let G := actualPathBracketPair P J b hW x (A' x) L
        G.2+G.1+extraAxisPrice P J b U a d x (A' x) L (ax x) ∂Λ.fst

set_option maxHeartbeats 1000000 in
theorem actual_whole_row_price (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    (b : ℝ) (hb : b^2≤1/128) {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (A' : X→Y→T→X) (hA : ∀ x i,Measurable (fun y => A' x y i))
    (L : ℕ) (hL : 1≤L) (ax : X→Option (LocalAxis U a (pathRadius d))) :
    let hW := (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1
    let Z := (phasePrices Λ J b hW A' L).2
    let P := endPoint L
    let C := ENNReal.ofReal (8*(P+2)^2*Real.exp 3)
    let τ := ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ)))
    let D := ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)
    wholeRow Λ J b hW A' L ax ≤ (3*(1+C))*(Z+τ*D) := by
  classical
  intro hW Z P C τ D
  let K := fun x : X => klDiv (Λ.condKernel x) γ
  let G := fun x : X => actualPathBracketPair (Λ.condKernel x) J b hW x (A' x) L
  have hPhaseD := phase_conditional_entropy_eq Λ νX γ hPhase
  have hDconv : klDiv Λ (Λ.fst.prod γ)=D := by
    dsimp only [D]
    rw [←hPhaseD.2.2,ENNReal.ofReal_toReal hPhaseD.2.1]
  have hInt : (∫⁻ x,K x ∂Λ.fst)=D := by
    have h := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X γ)
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at h
    exact (by simpa only [K,Kernel.const_apply] using h.symm : (∫⁻ x,K x ∂Λ.fst)=klDiv Λ (Λ.fst.prod γ)).trans hDconv
  have hMK : Measurable K := by simpa only [K,Kernel.const_apply] using
    (Kernel.measurable_klDiv Λ.condKernel (Kernel.const X γ))
  have hKL := ae_lt_top hMK (hInt.symm ▸ (show D≠⊤ from ENNReal.ofReal_ne_top))
  have hT (x : X) : extraAxisPrice (Λ.condKernel x) J b U a d x (A' x) L (ax x) ≤ 2*((G x).2+(G x).1) := by
    cases h : ax x with
    | none => exact bot_le
    | some ψ =>
      exact actual_axis_in_same_bracket (Λ.condKernel x) J b hb hk ha hU hsc hLip
        x₀ hmode d hd ψ.small x (A' x) (hA x) L ψ.pos ψ.lt_one ψ.flow ψ.ode
  have hCfin : C≠⊤ := ENNReal.ofReal_ne_top
  have hF : 3*(1+C)≠(⊤:ℝ≥0∞) := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by norm_num,hCfin⟩)
  change _ ≤ (3*(1+C))*((∫⁻ x,(G x).2 ∂Λ.fst)+τ*D)
  have hmeas : Measurable (fun x : X => τ*K x) := measurable_const.mul hMK
  rw [←hInt,←lintegral_const_mul _ hMK,←lintegral_add_right _ hmeas,
    ←lintegral_const_mul' _ _ hF]
  apply lintegral_mono_ae
  filter_upwards [hKL] with x hx
  have hQ : (G x).1 ≤ C*((G x).2+τ*K x) :=
    actual_path_Hj_priceOU (Λ.condKernel x) J hJ hb hk ha hx.ne hU hsc hLip x₀ hmode x d hd (A' x) (hA x) L hL
  change (G x).2+(G x).1+_≤_
  calc
    _ ≤ (G x).2+(G x).1+2*((G x).2+(G x).1) := add_le_add_right (hT x) _
    _ = 3*((G x).2+(G x).1) := by ring
    _ ≤ 3*((G x).2+C*((G x).2+τ*K x)) := mul_le_mul_right (add_le_add_right hQ _) _
    _ ≤ 3*(((G x).2+τ*K x)+C*((G x).2+τ*K x)) :=
      mul_le_mul_right (add_le_add_left (self_le_add_right _ _) _) _
    _ = _ := by ring

end
end ColdStartV13.ClockPathSpareRieszBank
