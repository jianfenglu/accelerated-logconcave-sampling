import ColdStartV13.VisitStackWholeTreeFrozenNativeRead
import ColdStartV13.VisitStackWholeTreeFirstTestedRow
import ColdStartV13.VisitStackWholeNativeDerivative

namespace ColdStartV13.VisitStackWholeTreeFrozenHSTested
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.VisitGrid
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath (Program weightsOk)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackNativeFibreChart (KnownFibres native_equiv)
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq restrict_norm_sq)
open ColdStartV13.VisitStackWholeTreeTestedRows (row_test)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH native_first)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead liftField liftField_reg smooth_mono)
open ColdStartV13.VisitStackWholeNativeDerivative (secondC firstC full_tested)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "Y" => ArraySpace m d
local notation "T" => Tape X n
local notation "S" => State d m

/-- One literal original `L · ∂W` row, differentiated holding the
full observed tree array and the spatial test vector fixed. Its
curvature belongs to the same exact physical Book as the first W
row, without any independent local-inverse or raw frozen test. -/
theorem actual {B K s : ℕ} {κ : ℝ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x)
    (R : Radii n) (P : Program X n) (hS : smooth 2 P)
    (hReal : Realized (posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (hFib : KnownFibres P) (hR : unitRadii R) (hW : weightsOk (scaled R P))
    {Q : NNReal} (hmix : mixedBlocks Q R P) (hcap : (Q:ℝ)*(2+2*(n:ℝ))≤1/4)
    (hChart : LipschitzWith 2 (VisitStackScaledPath.chart (scaled R P)))
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : S≃S) (hPos : ∀y,(C y).1=y.1) (hC : Differentiable ℝ C)
    (hCi : Differentiable ℝ C.symm)
    (i : Idx n) (hRow : ∀y,readBlock (label r i) (C y).2=readBlock (label r i) (fitted r hr e y).2)
    (wgt : Fin m→ℝ) (hwgt : ∀j,wgt j≠0) (hScale : ∀j,wgt (label r j)=relativeRadius R j)
    (hInv : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) wgt hwgt)
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hSC hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    ∃ H : Reads X n→X→ℝ, DiscreteH F μ R H ∧ (∀Z z,0≤H Z z) ∧
      ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) (a' : Y)
        (b : Fin m→ℝ) (x z : X),
        let ρ := fun u : X=>nativeRead R P (u,selectArray r (C.symm (u,a')).2)
        let W := fun u : X=>readBlock (label r i) (dArray C (C.symm (u,a')) (lift b z)-lift b z)
        hsSq basis (fderiv ℝ (fun u=>wgt (label r i) • W u) x)≤
          secondC q a n (Fintype.card (Cube (s*B)))*(8*(2+2*(n:ℝ)))^2*
            (∑j,(b j)^2)*H (ρ x) z := by
  intro q a F μ
  obtain ⟨H,hH,hBound⟩ := full_tested hB hK hdy hCut hk hU hSC hLip x₀ hmode R P hS hReal hR hW hmix hcap
  obtain ⟨H₀,hH₀,hNonneg,_⟩ := native_first hB hK hdy hCut hk hU hSC hLip x₀ hmode
    R P (smooth_mono (by norm_num) P hS) hReal
  have hEq := discreteH_unique F μ hH₀ hH
  subst H₀
  obtain ⟨c,hx,hObs,hc,_⟩ := native_equiv P hFib
  have hF : fitted r hr e=fullFor r hr c := fitted_eq r hr P e c he hx hObs
  have hCh : Differentiable ℝ (fitted r hr e) :=
    ((parallelChart_jets r.pack r.fill (pack_fill r hr) e heD heI).1).differentiable (by norm_num)
  have hFull : Differentiable ℝ (fullFor r hr c) := hF ▸ hCh
  refine ⟨H,hH,hNonneg,?_⟩
  intro I hI basis a' b x z ρ W
  let α := fun u : X=>selectArray r (C.symm (u,a')).2
  let v := fromRows (fun j=>b (label r j))
  let G := fun u : X=>liftField P (colArray v z) (u,α u)
  let F₀ : A→L[ℝ]Y := (fillArray r).comp (forward R)
  let O : A→L[ℝ]X := (readBlock (label r i)).comp F₀
  have hα : Differentiable ℝ α :=
    (selectArray r).differentiable.comp (differentiable_snd.comp
      (hCi.comp (differentiable_id.prodMk (differentiable_const a'))))
  have hG : DifferentiableAt ℝ G x := by
    let input : X→X×A := fun u=>(u,α u)
    have hArg : DifferentiableAt ℝ input x := by
      have hId : DifferentiableAt ℝ (id : X→X) x := differentiableAt_id
      exact hId.prodMk (hα x)
    have hLift : DifferentiableAt ℝ (liftField P (colArray v z)) (input x) :=
      (liftField_reg P hS (colArray v z)).differentiable one_ne_zero (input x)
    have eG : (liftField P (colArray v z)) ∘ input=G := rfl
    rw [←eG]
    exact hLift.comp x hArg
  let δ := assignedRadius r R
  let hδ := fun k=>(assignedRadius_pos r R k).ne'
  have hδwgt : δ (label r i)=wgt (label r i) :=
    (assignedRadius_at r hr R i).trans (hScale i).symm
  have hFun : (fun u=>wgt (label r i) • W u)=O ∘ G := by
    funext u
    let y := C.symm (u,a')
    have hy : y.1=u := (hPos y).symm.trans (congrArg Prod.fst (C.apply_symm_apply (u,a')))
    have hA := full_array_displacement r hr c hx (hc.differentiable (by norm_num)) hFull y.1 y.2 z b
    rw [show (fun t=>(c (y.1,t)).2)=fun t=>observedArray P (y.1,t) from funext fun t=>hObs (y.1,t)] at hA
    have hDisp : dArray (fitted r hr e) y (lift b z)-lift b z=fillArray r (G u) := by
      rw [hF]
      change dArray (fullFor r hr c) y (lift b z)-lift b z=
        fillArray r (liftField P (colArray v z) (u,selectArray r y.2))
      rw [←hy]
      exact hA
    have hh := congrArg (fun V : Y=>readBlock (label r i) V) (scale_filled r hr R (G u))
    change readBlock (label r i) (scale δ hδ (fillArray r (G u)))=O (G u) at hh
    rw [scaled_read,hδwgt] at hh
    change wgt (label r i) • readBlock (label r i) (dArray C y (lift b z)-lift b z)=_
    rw [row_test C (fitted r hr e) hC hCh (label r i) hRow y b z,hDisp]
    exact hh
  rw [hFun, (O.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  have hRestrict : hsSq basis (O.comp (fderiv ℝ G x))≤
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x))) := by
    unfold hsSq
    apply Finset.sum_le_sum
    intro j _
    let a := forward R (fderiv ℝ G x (basis j))
    change ‖readBlock (label r i) (fillArray r a)‖^2≤‖flatten a‖^2
    rw [←fill_energy r hr,full_energy]
    exact Finset.single_le_sum (fun k _=>sq_nonneg ‖readBlock k (fillArray r a)‖) (Finset.mem_univ _)
  have hSlope := VisitStackWholeTreeFrozenNativeRead.actual r R P wgt hwgt hScale C hPos hW hChart hInv a'
  have hdρ : ‖fderiv ℝ ρ x‖≤8*(2+2*(n:ℝ)) := by
    have h := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=x) hSlope
    simpa only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat,NNReal.coe_natCast] using h
  have hV : ‖v‖^2≤∑j,(b j)^2 := restrict_norm_sq r b
  have ha' : 0<Precision.a B K := Precision.a_pos (by omega : 1≤K)
  have ha : 0≤a := ha'.le
  let Q₀ := secondC q a n (Fintype.card (Cube (s*B)))
  have hQ : 0≤Q₀ := by dsimp only [Q₀]; unfold secondC firstC; positivity
  have hNative := hBound basis α x (hα x) v z
  change hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x))) ≤
    Q₀*‖fderiv ℝ ρ x‖^2*‖v‖^2*H (ρ x) z at hNative
  exact hRestrict.trans (hNative.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdρ 2) hQ) hV
        (sq_nonneg _) (mul_nonneg hQ (sq_nonneg _)))
      (hNonneg (ρ x) z)))

end
end ColdStartV13.VisitStackWholeTreeFrozenHSTested
#print axioms ColdStartV13.VisitStackWholeTreeFrozenHSTested.actual
