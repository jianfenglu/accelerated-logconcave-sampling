import ColdStartV13.V13GainCSecondInverseCuts
import ColdStartV13.V13GainCFirstForce
import ColdStartV13.V13GainCombinedRows
import ColdStartV13.V13GainCFirstReadPath

/-!
# Rank-four two-end-cut bound of the actual source force Jacobian

The B row in the Appendix A gain prefix is DQ, where Q is the
positive-width posterior force on the same ordered continuum
center. The actual D²B is the third derivative of Q with its last
slot used as the matrix column. Testing either end against the
other three coordinates uses allTests, not pointwise op norms.
-/
namespace ColdStartV13.V13GainCSecondForce

open Finset Set ContinuousLinearMap MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.RegSpaceOperatorNorm ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCRankFourCross ColdStartV13.V13GainCSecondInverseCuts
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I]

private def sourceCoeff₂ (T : RankFour I) : Tensor (PUnit.{1}⊕Fin 3) I :=
  fun q=>T (q (.inl PUnit.unit)) (q (.inr 2)) (q (.inr 1)) (q (.inr 0))

private def forceWords (q : DerivColumn2 I) : Fin 3→I :=
  Fin.cons q.1.2 (Fin.cons q.1.1 fun _ : Fin 1=>q.2)

omit [Fintype I] in
private theorem forceWords_injective : Function.Injective (forceWords (I:=I)) := by
  intro q q' h
  exact Prod.ext (Prod.ext (congrFun h 1) (congrFun h 0)) (congrFun h 2)

set_option maxHeartbeats 780000 in
private theorem outputSplit_of_allTests₂ {T : RankFour I} {c : ℝ}
    (h : allTests (sourceCoeff₂ T) (fun _ w=>Real.sqrt (energy w)) c) :
    splitBound (outputSplit₂ T) c := by
  classical
  intro u v
  let s : PUnit.{1}⊕Fin 3 := .inl PUnit.unit
  let rest := {i : PUnit.{1}⊕Fin 3 // i≠s}
  let E : DerivColumn2 I ↪ (rest→I) :=
    { toFun := fun q i=>
        match i with
        | ⟨.inl t,h⟩ => False.elim (h (by cases t; rfl))
        | ⟨.inr k,_⟩ => forceWords q k
      inj' := by
        intro q w h
        apply forceWords_injective
        funext k
        exact congrFun h ⟨.inr k,Sum.inr_ne_inl⟩ }
  let _ : Fintype rest := Fintype.ofFinite _
  let M : (rest→I)→ℝ := testAt (sourceCoeff₂ T) s u
  let g := M ∘ E
  have hg (q : DerivColumn2 I) : g q = ∑ i,u i*T i q.2 q.1.1 q.1.2 := by
    unfold g Function.comp M testAt sourceCoeff₂
    apply sum_congr rfl
    intro i _
    congr 1
    simp only [dite_eq_left (show (Sum.inl PUnit.unit : PUnit.{1}⊕Fin 3)=s from rfl),
      dite_eq_right (show (Sum.inr (2:Fin 3) : PUnit.{1}⊕Fin 3)≠s from Sum.inr_ne_inl),
      dite_eq_right (show (Sum.inr (1:Fin 3) : PUnit.{1}⊕Fin 3)≠s from Sum.inr_ne_inl),
      dite_eq_right (show (Sum.inr (0:Fin 3) : PUnit.{1}⊕Fin 3)≠s from Sum.inr_ne_inl)]
    rfl
  have ht : Real.sqrt (energy M) ≤ c*Real.sqrt (energy u) := by
    simpa only [M,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] using h s u
  have hr : energy g≤energy M := by
    calc
      _ = ∑ q ∈ (univ : Finset (DerivColumn2 I)).image E,(M q)^2 := by
        unfold energy
        rw [sum_image E.injective.injOn]
        rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
  have he : (∑ i,u i*action (outputSplit₂ T) v i) = ∑ q,g q*v q := by
    simp only [hg,action,outputSplit₂,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  have hc := Real.sqrt_le_sqrt
    (sum_mul_sq_le_sq_mul_sq (univ : Finset (DerivColumn2 I)) g v)
  change Real.sqrt ((∑ q,g q*v q)^2)≤Real.sqrt (energy g*energy v) at hc
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (energy_nonneg g)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hr).trans ht) (Real.sqrt_nonneg _))

set_option maxHeartbeats 850000 in
private theorem twoCuts_of_allTests₂ {T : RankFour I} {c : ℝ}
    (h : allTests (sourceCoeff₂ T) (fun _ w=>Real.sqrt (energy w)) c) : twoCuts₂ T c := by
  refine ⟨outputSplit_of_allTests₂ h,?_⟩
  let e : Equiv.Perm (PUnit.{1}⊕Fin 3) := Equiv.swap (.inl PUnit.unit) (.inr 2)
  have he : sourceCoeff₂ (swapEnds₂ T)=rename e (sourceCoeff₂ T) := by
    funext q
    have h01 : (Sum.inr (0:Fin 3) : PUnit.{1}⊕Fin 3) ≠ .inl PUnit.unit := by decide
    have h02 : (Sum.inr (0:Fin 3) : PUnit.{1}⊕Fin 3) ≠ .inr 2 := by decide
    have h11 : (Sum.inr (1:Fin 3) : PUnit.{1}⊕Fin 3) ≠ .inl PUnit.unit := by decide
    have h12 : (Sum.inr (1:Fin 3) : PUnit.{1}⊕Fin 3) ≠ .inr 2 := by decide
    unfold sourceCoeff₂ swapEnds₂ rename e
    simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h01 h02,Equiv.swap_apply_of_ne_of_ne h11 h12]
  have h' : allTests (rename e (sourceCoeff₂ T)) (fun _ w=>Real.sqrt (energy w)) c :=
    allTests_rename e h
  have hi : allTests (sourceCoeff₂ (swapEnds₂ T)) (fun _ w=>Real.sqrt (energy w)) c := he.symm ▸ h'
  exact outputSplit_of_allTests₂ hi

variable [DecidableEq I]

/-- Exact alignment of the real Fréchet third jet and the two
spatial derivative axes plus the actual matrix column of B=DQ. -/
private theorem sourceCoeff_third (Q : V I→V I) (ρ : ℝ) (x : V I) :
    sourceCoeff₂ (coeff₂ (fun v w=>ρ^2 • inverseD₂ (fderiv ℝ Q) x v w)) =
      coeffTensor (ρ^2 • iteratedFDeriv ℝ 3 Q x) := by
  funext q
  unfold sourceCoeff₂ coeff₂ inverseD₂ coeffTensor
  let m := fun k : Fin 3=>basisDir (q (Sum.inr k))
  have hi : Fin.init m = Fin.snoc (fun _ : Fin 1=>basisDir (q (.inr 0)))
      (basisDir (q (.inr 1))) := by
    funext k
    fin_cases k <;> rfl
  have hh : iteratedFDeriv ℝ 3 Q x m =
      iteratedFDeriv ℝ 2 (fderiv ℝ Q) x
        (Fin.snoc (fun _ : Fin 1=>basisDir (q (.inr 0))) (basisDir (q (.inr 1))))
        (basisDir (q (.inr 2))) := by
    rw [iteratedFDeriv_succ_apply_right,hi]; rfl
  simpa only [smul_apply,PiLp.smul_apply,m] using
    congrArg (fun f : V I=>(ρ^2 • f) (q (.inl PUnit.unit))) hh.symm

set_option maxHeartbeats 850000 in
/-- The Appendix A bound on the actual two distinguished cuts of
ρ²D²(DQ). The unscaled norm is a separate domination bound for
differentiating a signed prefix integral twice. -/
theorem secondCuts_scaled_source_force (Q : V I→V I) (x : V I)
    {a r ρ : ℝ} (ha : 0≤a) (hr : 0<r) (hρ : 0<ρ)
    (hs : allSplits (coeffTensor (jet Q x 3)) (a*(32*r)^3*(r*ρ)/(r*ρ)^3))
    (ht : allTests (coeffTensor (jet Q x 3)) (fun _ v=>Real.sqrt (energy v))
      (a*(32*r)^3*(r*ρ)/(r*ρ)^3)) :
    secondCuts ρ (fderiv ℝ Q) x (196608*a*r) ∧
      ‖iteratedFDeriv ℝ 2 (fderiv ℝ Q) x‖≤196608*a*r/ρ^2 := by
  have hρ2 : 0≤6*ρ^2 := by positivity
  have hu := scaled_controls hs ht (a:=6*ρ^2) hρ2
  have h0 : (6*ρ^2)*(a*(32*r)^3*(r*ρ)/(r*ρ)^3)=196608*a*r := by
    field_simp; ring
  rw [h0,← coeffTensor_smul] at hu
  have h1 : (6*ρ^2) • jet Q x 3=ρ^2 • iteratedFDeriv ℝ 3 Q x := by
    rw [jet,smul_smul]
    norm_num [Nat.factorial]
    rw [show 6*ρ^2*(1/6:ℝ)=ρ^2 by ring]
  rw [h1] at hu
  refine ⟨twoCuts_of_allTests₂ ((sourceCoeff_third Q ρ x).symm ▸ hu.2),?_⟩
  have h := multilinear_norm_le_split (by decide : (0:ℕ)<3) _ (by positivity) hu.1
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg ρ),← norm_iteratedFDeriv_fderiv (n:=2)] at h
  exact (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by simpa only [mul_comm] using h)

open ColdStartV13.V13GainCombinedRows ColdStartV13.V13GainCFirstReadPath
open ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.V13GainPhysicalRows
open ColdStartV13.VisitGrid ColdStartV13.VisitShift

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- Produce the verified B₂ bound on the original scheduled center
which solves the original signed continuum equation. No revised
center, radius, width, or row coefficient is selected. -/
theorem scheduled_actual_B_second_rows
    {U : V ι→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let θ := tilt R L z
    let ρ := radial t θ
    let g := orderedGain t θ
    let d : GainInput (J:=Bool) (ι:=ι)→L[ℝ] C(UnitInterval,V ι) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let F := scaledPotential U a
    ∃ Y : GainInput (J:=Bool) (ι:=ι)→C(UnitInterval,V ι), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i = ∫ s,gainKernel w (slope t θ) i s •
        posteriorForce F (extend (width r t θ) s) (extend (Y y) s) ∂pathMeasure) ∧
      ∀ s x,
        let B := fderiv ℝ (actualPaddedQ F (width r t θ) Y s)
        secondCuts ρ B x (196608*(a:ℝ)*r) ∧
          ‖iteratedFDeriv ℝ 2 B x‖≤196608*(a:ℝ)*r/ρ^2 := by
  intro a R t θ ρ g d w F
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+θ^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have hρ : 0<ρ := Real.sqrt_pos.mpr (by linarith : 0<1-t^2-θ^2)
  obtain ⟨Y,hY,hEq,hXY⟩ := scheduled_actual_combined_rows hk hK hn hA hsc hdU hLip
    x₀ hmode row p L v z hL hv hz
  refine ⟨Y,hY,hEq,?_⟩
  intro s x
  obtain ⟨hs,ht⟩ := ((hXY none x 3 (by decide)).2).2 s
  have hQeq : actualPaddedQ F (width r t θ) Y s =
      (fun y : GainInput (J:=Bool) (ι:=ι)=>includeBlock (none : Option Bool)
        (posteriorForce F (extend (width r t θ) s) (extend (Y y) s))) := by
    funext y
    rfl
  exact secondCuts_scaled_source_force (actualPaddedQ F (width r t θ) Y s) x
    a.coe_nonneg hr hρ
    (by rw [hQeq]; simpa only [rowTensor,sub_zero,F,a,t,θ,R,ρ] using hs)
    (by rw [hQeq]; simpa only [rowTensor,sub_zero,F,a,t,θ,R,ρ] using ht)

end
end ColdStartV13.V13GainCSecondForce
