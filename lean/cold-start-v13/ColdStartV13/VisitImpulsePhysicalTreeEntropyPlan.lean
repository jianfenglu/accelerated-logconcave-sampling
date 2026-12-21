import ColdStartV13.VisitImpulseConcreteClockCore
import ColdStartV13.VisitImpulseEntropyNativeCore
import ColdStartV13.VisitComplementCoordinates
import ColdStartV13.VisitTerminalBlockPrice
import ColdStartV13.VisitTerminalCenterBudget
import ColdStartV13.LocalZeroGainLag
import ColdStartV13.LocalZeroGainCoordinates
import ColdStartV13.ClockTableHessian
import ColdStartV13.VisitImpulseEntropyFollow
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitImpulseEntropyClockCore
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import ColdStartV13.VisitStackJacobianEnvelope
import ColdStartV13.VisitTerminalAllVisitChart
import ColdStartV13.VisitTerminalRawCenter
import ColdStartV13.VisitStackActualLocalPrice


namespace ColdStartV13.VisitImpulseOrthogonalSlot
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical ColdStartV13.VisitImpulseReferenceRead
open ColdStartV13.ComparisonPhysicalDraws
open WithLp
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {X E S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace S]

def fromLp (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] :
    WithLp 2 (X×Y) ≃ᵐ X×Y := (MeasurableEquiv.toLp 2 (X×Y)).symm

/-- An orthogonal read at exactly one selected fitted block. Everything
outside that block remains in the explicit kernel subspace. -/
def split (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    E≃ᵐComplement Q×X :=
  (readCompIsometry Q hQ).toMeasurableEquiv.trans
    ((fromLp X (Complement Q)).trans ((MeasurableEquiv.prodComm : X×Complement Q≃ᵐComplement Q×X)))

theorem split_apply (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) (z : E) :
    split Q hQ z=(remComp Q hQ z,Q.adjoint z) := rfl

theorem split_reference (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    (stdGaussian E).map (split Q hQ)=(stdGaussian (Complement Q)).prod (stdGaussian X) := by
  let R := remComp Q hQ
  have hR : R ∘ remainder Q=R := funext (remComp_remainder Q hQ)
  have hI := (projection_indep_remainder Q hQ).comp measurable_id R.continuous.measurable
  rw [Function.id_comp,hR] at hI
  change (stdGaussian E).map (fun z=>(R z,Q.adjoint z))=_
  rw [hI.symm.map_prod_eq_prod_map_map R.continuous.measurable.aemeasurable
    Q.adjoint.continuous.measurable.aemeasurable,remComp_stdGaussian Q hQ,projection_stdGaussian Q hQ]

/-- Same unaltered side under a displacement on the physically
inserted selected block, and the exact new coordinate. -/
theorem split_add (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (y : E) (v : X) :
    split Q hQ (y+Q v)=(remComp Q hQ y,Q.adjoint y+v) := by
  have hv : Q.adjoint (Q v)=v := congrArg (fun T : X→L[ℝ]X=>T v) hQ
  have h0 : remComp Q hQ (Q v)=0 := by
    apply Subtype.ext
    change Q v-Q (Q.adjoint (Q v))=0
    rw [hv,sub_self]
  rw [split_apply,map_add,h0,add_zero,map_add,hv]

def sideSplit (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    S×E≃ᵐ(S×Complement Q)×X :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl S) (split Q hQ)).trans MeasurableEquiv.prodAssoc.symm

theorem split_full_reference (μ : Measure S) [IsProbabilityMeasure μ]
    (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    (μ.prod (stdGaussian E)).map (sideSplit Q hQ) =
      (μ.prod (stdGaussian (Complement Q))).prod (stdGaussian X) := by
  let Γ := stdGaussian X
  let D := stdGaussian (Complement Q)
  let F : (S×Complement Q)×X≃ᵐS×(Complement Q×X) := MeasurableEquiv.prodAssoc
  have hF : ((μ.prod D).prod Γ).map F=μ.prod (D.prod Γ) :=
    (measurePreserving_prodAssoc μ D Γ).map_eq
  change (μ.prod (stdGaussian E)).map (⇑F.symm ∘ Prod.map id (split Q hQ))=_
  rw [←Measure.map_map F.symm.measurable (measurable_id.prodMap (split Q hQ).measurable),
    ←Measure.map_prod_map _ _ measurable_id (split Q hQ).measurable,Measure.map_id,split_reference,
    ←hF,Measure.map_map F.symm.measurable F.measurable,
    show (F.symm : S×(Complement Q×X)→(S×Complement Q)×X) ∘ F = id from funext F.symm_apply_apply,
    Measure.map_id]

/-- The block read's L² Hilbert structure does not change its
physical two-Gaussian fibre measure. -/
theorem pair_gaussian :
    (stdGaussian (WithLp 2 (X×X))).map (WithLp.ofLp (p:=2))=(stdGaussian X).prod (stdGaussian X) := by
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hp : ((stdGaussian X).prod (stdGaussian X)).map (WithLp.toLp 2)=
      stdGaussian (WithLp 2 (X×X)) := by
    apply Measure.ext_of_charFun
    funext t
    have hn : ‖t‖^2=‖t.ofLp.1‖^2+‖t.ofLp.2‖^2 := by
      rw [←real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    have h : (↑‖t‖:ℂ)^2=(↑‖t.ofLp.1‖:ℂ)^2+(↑‖t.ofLp.2‖:ℂ)^2 := by exact_mod_cast hn
    rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,h,←Complex.exp_add]
    congr 1
    ring
  rw [←hp,Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
  simp only [Function.comp_def, Measure.map_id']

def pairSideSplit (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) :
    S×E≃ᵐ(S×Complement Q)×(X×X) :=
  (sideSplit Q hQ).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (fromLp X X))

theorem pair_full_reference (μ : Measure S) [IsProbabilityMeasure μ]
    (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) :
    (μ.prod (stdGaussian E)).map (pairSideSplit Q hQ) =
      (μ.prod (stdGaussian (Complement Q))).prod ((stdGaussian X).prod (stdGaussian X)) := by
  change (μ.prod (stdGaussian E)).map (Prod.map id (WithLp.ofLp (p:=2)) ∘ sideSplit Q hQ)=_
  rw [←Measure.map_map (measurable_id.prodMap (WithLp.measurable_ofLp 2 _)) (sideSplit Q hQ).measurable,
    split_full_reference,←Measure.map_prod_map _ _ measurable_id (WithLp.measurable_ofLp 2 _),
    Measure.map_id,pair_gaussian]


/-- Actual read of two distinct full-array slots, using the same basis
insertion as the terminal native pack. -/
def pairInsertion {n d : ℕ} (i j : Fin n) :
    WithLp 2 (Space d×Space d)→L[ℝ]ArraySpace n d :=
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).toContinuousLinearMap
  (lift (basis i)).comp ((ContinuousLinearMap.fst ℝ _ _).comp T)+
    (lift (basis j)).comp ((ContinuousLinearMap.snd ℝ _ _).comp T)

theorem lift_inner {n d : ℕ} (e l : Fin n→ℝ) (v w : Space d) :
    inner ℝ (lift e v) (lift l w)=(∑ i,e i*l i)*inner ℝ v w := by
  rw [←(lift e).adjoint_inner_right]
  change inner ℝ v (((lift e).adjoint.comp (lift l)) w)=_
  rw [lift_dot,smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right]

theorem pairInsertion_unit {n d : ℕ} (i j : Fin n) (hn : i≠j) :
    (pairInsertion (d:=d) i j).adjoint.comp (pairInsertion i j)=ContinuousLinearMap.id ℝ _ := by
  have hS {i j : Fin n} (h : i≠j) : ∑ k,basis i k*basis j k=0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k=i
    · subst k
      simp [basis,h]
    · simp [basis,hk]
  have hE (i : Fin n) : ∑ k,basis i k*basis i k=1 := by
    simpa only [pow_two] using basis_unit i
  ext1 x
  apply ext_inner_left ℝ
  intro y
  rw [comp_apply,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.id_apply]
  change inner ℝ (lift (basis i) y.ofLp.1+lift (basis j) y.ofLp.2)
    (lift (basis i) x.ofLp.1+lift (basis j) x.ofLp.2)=inner ℝ y x
  simp only [inner_add_left,inner_add_right,lift_inner,hE,hS hn,hS hn.symm,
    one_mul,zero_mul,add_zero,zero_add,WithLp.prod_inner_apply]

theorem pairInsertion_read {n d : ℕ} (i j : Fin n) (z : ArraySpace n d) :
    ((pairInsertion i j).adjoint z).ofLp=(readBlock i z,readBlock j z) := by
  have h (l : Fin n) : (lift (d:=d) (basis l)).adjoint z=readBlock l z := by
    ext a
    rw [basis_adjoint,readBlock_apply]
  have hQ : (pairInsertion i j).adjoint z=WithLp.toLp 2 (readBlock i z,readBlock j z) := by
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (lift (basis i) y.ofLp.1+lift (basis j) y.ofLp.2) z=_
    rw [inner_add_left,←(lift (basis i)).adjoint_inner_right,←(lift (basis j)).adjoint_inner_right,h,h]
    rfl
  rw [hQ,WithLp.ofLp_toLp]

end
end ColdStartV13.VisitImpulseOrthogonalSlot

#print axioms ColdStartV13.VisitImpulseOrthogonalSlot.split_full_reference

#print axioms ColdStartV13.VisitImpulseOrthogonalSlot.pair_full_reference
#print axioms ColdStartV13.VisitImpulseOrthogonalSlot.pairInsertion_unit
#print axioms ColdStartV13.VisitImpulseOrthogonalSlot.pairInsertion_read


namespace ColdStartV13.VisitImpulseScheduledFibrePrice
open Set
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshLocalRows ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainLag ColdStartV13.VisitTerminalBlockPrice
open ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning
open scoped NNReal
noncomputable section

/-- Exact original Φ⁰ uses the signed version of the native priced
pair correction at the literal (u,0,1/2) input. -/
theorem signed_correction {d p : ℕ} {q L r : ℝ} (F : Frame p q L (Space d))
    (hr : 0<r) (hr1 : r≤1) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (x : Space d) (z : Space d×Space d) :
    let t : Times := (⟨u,hu⟩,⟨0,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)
    LocalZeroGainBlock.correction F hr hr1 u (x,z) =
      -VisitFreshLiteralPair.correction F hr hr1 t x z := by
  intro t
  have hW := zeroRowW_eq p q L r u
  have hG := zeroRowG_eq p q L r u
  rw [LocalZeroGainBlock.correction,VisitFreshLiteralPair.correction,hW,hG]; rfl

/-- A real scheduled comparison frame gives every literal zero-gain
fibre the actual near-identity constant, uniformly in clock time.
The original force regularity premise is discharged, not postulated. -/
theorem scheduled {d A K s : ℕ} {κ r : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let k := VisitTerminalBlockPrice.D A K hK
    k<1 ∧
      (∀ v : ℝ,0<v→ ContDiff ℝ 1 (F.force v)) ∧
      ∀ u∈Icc (0:ℝ) 1, LipschitzWith k (LocalZeroGainBlock.correction F hr hr1 u) := by
  intro F k
  have hkS := small hA hK hdy hCut
  have hk' : k<1 := by
    apply NNReal.coe_lt_coe.mp
    change (VisitTerminalBlockPrice.D A K hK:ℝ)<1
    nlinarith only [hkS,mul_nonneg (NNReal.coe_nonneg (VisitTerminalBlockPrice.D A K hK))
      (show 0≤(K:ℝ) by positivity)]
  have hA₀ : 0<Precision.a A K := Precision.a_pos (by omega)
  have hForce (v : ℝ) (hv : 0<v) : ContDiff ℝ 1 (F.force v) := by
    have hx : F.force=fun v=>meanForce (gibbs (scaledPotential U (Precision.a A K)))
      (scaledPotential U (Precision.a A K)) v := by
      unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = hData
      rcases hData with ⟨_,_,_,_,_,_,_⟩
      rfl
    rw [hx]
    exact ClockTableHessian.actual_physical_force_smooth hk hA₀ hU hSC hLip x₀ hmode v hv 1
  refine ⟨hk',hForce,?_⟩
  intro u hu
  let t : Times := (⟨u,hu⟩,⟨0,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)
  have hP := (raw_pair (r:=r) hA hK hdy hCut hk hr hr1 hU hSC hLip x₀ hmode t).2
  have he : LocalZeroGainBlock.correction F hr hr1 u =
     -(fun z : Space d×(Space d×Space d)=>VisitFreshLiteralPair.correction F hr hr1 t z.1 z.2) := by
    funext z
    exact signed_correction F hr hr1 hu z.1 z.2
  rw [he]
  exact hP.lip.neg


/-- The original contraction certificate gives the exact initial
Fejér block's uniformly positive Jacobian margin. -/
theorem root_small {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    F.lip*(1-F.lip*F.rootBound)⁻¹<1 := by
  intro F
  have hFrame : ((F.lip:ℝ)=Precision.a A K) ∧
      ((F.rootBound:ℝ)=rowBound (s*A) (Precision.q A K)) := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨_,_,_,_,_,_,_⟩
    exact ⟨rfl,rfl⟩
  have hM : (F.lip:ℝ)*(F.rootBound:ℝ)≤1/8 := by
    rw [hFrame.1,hFrame.2]
    exact LocalZeroGainCoordinates.scheduled_local_residual_constant hA hK hdy hCut
  obtain ⟨_,hq,hqh,_,_,_,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have ha : (F.lip:ℝ)≤1/2 := by
    rw [hFrame.1]
    exact (show Precision.q A K ^ A ≤ Precision.q A K from
      pow_le_of_le_one hq.le (hqh.trans (by norm_num)) (by omega : A≠0)).trans hqh
  have hle : F.lip*F.rootBound≤1 := by
    apply NNReal.coe_le_coe.mp
    push_cast
    linarith
  apply NNReal.coe_lt_coe.mp
  rw [NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_sub hle,NNReal.coe_one,NNReal.coe_mul,←div_eq_mul_inv]
  exact (div_lt_iff₀ (show 0<1-(F.lip:ℝ)*(F.rootBound:ℝ) by linarith)).2 (by linarith)

end
end ColdStartV13.VisitImpulseScheduledFibrePrice
#print axioms ColdStartV13.VisitImpulseScheduledFibrePrice.scheduled
#print axioms ColdStartV13.VisitImpulseScheduledFibrePrice.root_small


namespace ColdStartV13.VisitImpulsePhysicalTreeFactor
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitImpulseLayerFactor
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead
open ContinuousLinearMap WithLp
noncomputable section
variable {p h d : ℕ}

theorem native_trans (E F : B p h d≃B p h d) :
    native (E.trans F) = (native E).trans (native F) := by
  apply Equiv.ext
  intro z
  let P := pack p h d
  let L := fill p h d
  have hPE (x : State d (M p h)) : P (native E x)=E (P x) :=
    read_replace _ _ (right_inv p h d) E x
  change z+L (F (E (P z))-P z)=native E z+L (F (P (native E z))-P (native E z))
  rw [hPE]
  change z+L (F (E (P z))-P z)=z+L (E (P z)-P z)+L (F (E (P z))-E (P z))
  simp only [map_sub]
  abel

theorem native_refl :
    native (Equiv.refl (B p h d))=Equiv.refl (State d (M p h)) := by
  apply Equiv.ext
  intro z
  change z+fill p h d (pack p h d z-pack p h d z)=z
  simp

/-- Displacements of the true simultaneous-bank embedding change
only the selected W,G physical slots of the full array; this holds
on arbitrary ambient arrays, including every inactive tag. -/
theorem one_read {Z : Type*}
    (level : N p h→ℕ) (center : N p h→B p h d→Z)
    (F : N p h→Z→Space d×Space d≃Space d×Space d)
    (w : N p h) (z : State d (M p h)) :
    let T := native (VisitImpulseLayerFactor.equiv level center F w)
    let y := pack p h d z
    let C := F w (center w (ColdStartV13.VisitTerminalAllLayers.earlier level (level w) y)) (y.2 w)
    (T z).1=z.1 ∧
      (peek (slot (some (.inl w))) (T z),peek (slot (some (.inr w))) (T z))=C ∧
      ∀ j : Fin (M p h),j≠slot (some (.inl w))→j≠slot (some (.inr w))→peek j (T z)=peek j z := by
  intro T y C
  let H := (VisitImpulseLayerFactor.equiv level center F w) y-y
  have hH : T z=z+fill p h d H := rfl
  have hmain : pack p h d (T z)=(VisitImpulseLayerFactor.equiv level center F w) y :=
    read_replace _ _ (right_inv p h d) _ _
  have h0 : (T z).1=z.1 := by
    rw [hH]
    change z.1+H.1.1=z.1
    change z.1+(y.1.1-y.1.1)=z.1
    simp
  have hR (j : N p h) (hj : j≠w) : H.2 j=0 := by
    change ((if j=w then C else y.2 j)-y.2 j)=0
    rw [ite_eq_right hj,sub_self]
  have hC : (pack p h d (T z)).2 w=C := by
    rw [hmain]
    change (if w=w then C else y.2 w)=C
    rw [ite_eq_left rfl]
  refine ⟨h0,hC,?_⟩
  intro j hW hG
  rw [hH,map_add,inserted]
  suffices hs : (∑ k : Ix p h,if j=slot k then elem k H else 0)=0 by rw [hs,add_zero]
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hk
  · rcases k with _|k
    · change y.1.2-y.1.2=0
      simp
    · rcases k with u|u
      · have hu : u≠w := by intro he; subst u; exact hW hk
        change (H.2 u).1=0
        rw [hR u hu]
        rfl
      · have hu : u≠w := by intro he; subst u; exact hG hk
        change (H.2 u).2=0
        rw [hR u hu]
        rfl
  · rfl

end
end ColdStartV13.VisitImpulsePhysicalTreeFactor
#print axioms ColdStartV13.VisitImpulsePhysicalTreeFactor.native_trans
#print axioms ColdStartV13.VisitImpulsePhysicalTreeFactor.one_read


namespace ColdStartV13.VisitImpulseInitialAmbientRN
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.VisitImpulseFibreRN
open ColdStartV13.VisitImpulsePhysicalCoordinateRN ColdStartV13.VisitImpulseOrthogonalSlot
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree ColdStartV13.InitialBlockCoordinates
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementDensity
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup ColdStartV13.VisitNativeTranslatedReference ColdStartV13.FisherHeatPointwise
noncomputable section

variable {p d n : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d

def permute (V W Z : Type*) [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace Z] :
    (V×W)×Z≃ᵐ (V×Z)×W :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl V) (MeasurableEquiv.prodComm : W×Z≃ᵐZ×W)).trans
      MeasurableEquiv.prodAssoc.symm)

theorem apply_permute {V W Z : Type*} [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace Z]
    (z : (V×W)×Z) :
    permute V W Z z=((z.1.1,z.2),z.1.2) := rfl


set_option maxHeartbeats 800000 in
theorem defect_joint_measurable (F : Frame p q L X)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v)) :
    Measurable (fun z : X×X=>defect F z.1 z.2) := by
  have hB : ContDiff ℝ 1 (initialBlock F) := initialBlock_contDiff F hF one_ne_zero
  let L := ContinuousLinearMap.inr ℝ X X
  have hDf : Continuous (fun z : X×X=>(fderiv ℝ (initialBlock F) z).comp L) :=
    (hB.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have he (z : X×X) : fderiv ℝ (fun y=>initialBlock F (z.1,y)) z.2 =
      (fderiv ℝ (initialBlock F) z).comp L := by
    have hS : HasFDerivAt (fun y : X=>(z.1,y)) L z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hT : HasFDerivAt (initialBlock F) (fderiv ℝ (initialBlock F) z) (z.1,z.2) :=
      ((hB.differentiable one_ne_zero) z).hasFDerivAt
    exact (hT.comp z.2 hS).fderiv
  have hLog : Measurable (Real.log ∘ stdDensity (E:=X)) := stdDensity_contDiff.continuous.measurable.log
  unfold defect
  simp_rw [he]
  exact ((hLog.comp measurable_snd).sub (hLog.comp hB.continuous.measurable)).sub
    ((ContinuousLinearMap.continuous_det.comp hDf).measurable.log)

set_option maxHeartbeats 1300000 in
/-- The actual first Gaussian root block has its own Gaussian
reference at each fixed X and all untouched tags. The native full
array is recovered by the orthogonal split, not by a marginal law. -/
theorem actual (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v))
    (P : Measure X) [IsProbabilityMeasure P] (J : X→L[ℝ]A)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) :
    let R := P.prod (stdGaussian A)
    ∃ B : (X×A)≃ᵐ(X×A), R.map B≪R ∧
      (∀ y,(B y).1=y.1 ∧ remComp J hJ (B y).2=remComp J hJ y.2 ∧
        J.adjoint (B y).2=initialBlock F (y.1,J.adjoint y.2)) ∧
      ((fun y=>llr (R.map B) R (B y)) =ᵐ[R]
        fun y=>defect F y.1 (J.adjoint y.2)) := by
  intro R
  let E := sideSplit (S:=X) J hJ
  let S := X×Complement J
  let G := permute X (Complement J) X
  let D := (initialBlockJointHomeomorph F hp hsmall).toMeasurableEquiv
  let T : S×X≃ᵐS×X := (G.trans (MeasurableEquiv.prodCongr D (MeasurableEquiv.refl _))).trans G.symm
  have hT (z : S×X) : T z=(z.1,initialBlock F (z.1.1,z.2)) := by
    change G.symm (D (z.1.1,z.2),z.1.2)=_
    have hB : D (z.1.1,z.2)=initialBlockJoint F (z.1.1,z.2) :=
      initialBlockJointHomeomorph_apply F hp hsmall _
    rw [hB]
    rfl
  let ν := P.prod (stdGaussian (Complement J))
  let γ := stdGaussian X
  let K := Kernel.const S γ
  let : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (Kernel.const S γ))
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.prod (stdGaussian (Complement J))))
  let W : S×X→X×X := fun z=>(z.1.1,z.2)
  let j := (fun z : X×X=>defect F z.1 z.2) ∘ W
  have hW : Measurable W := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hj : Measurable j := (defect_joint_measurable F hF).comp hW
  have hν : R.map E=ν.prod γ := split_full_reference P J hJ
  have hA (z : S) : (K z).map (fun a=>(T (z,a)).2)≪K z := by
    simpa only [K,Kernel.const_apply,hT] using (initial_reference F hp hsmall hF z.1).1
  have hL (z : S) : (fun a=>llr ((K z).map (fun b=>(T (z,b)).2)) (K z) ((T (z,a)).2))
      =ᵐ[K z] fun a=>j (z,a) := by
    have hKz : K z=stdGaussian X := Kernel.const_apply _ _
    have hJz : (fun a : X=>j (z,a))=defect F z.1 := by
      funext a
      rfl
    rw [hKz,hJz]
    simp_rw [hT]
    exact (initial_reference F hp hsmall hF z.1).2
  have hFix (z : S×X) : (T z).1=z.1 := by
    rw [hT z]
  obtain ⟨ha,hj'⟩ := VisitImpulseFibreRN.lift ν K K T hFix j hj
    (ae_of_all _ hA) (ae_of_all _ hL)
  have hK : ν ⊗ₘ K=R.map E := by
    change ν ⊗ₘ Kernel.const S γ=R.map E
    rw [Measure.compProd_const,hν]
  rw [hK] at ha hj'
  obtain ⟨ha',hj''⟩ := conjugate R R E T j ha hj'
  let B := (E.trans T).trans E.symm
  have hB' (z : X×A) : E (B z)=T (E z) := by simp [B]
  have hE (z : X×A) : E z=((z.1,remComp J hJ z.2),J.adjoint z.2) := rfl
  have hRead (z : X×A) : (B z).1=z.1 ∧ remComp J hJ (B z).2=remComp J hJ z.2 ∧
      J.adjoint (B z).2=initialBlock F (z.1,J.adjoint z.2) := by
    have hz := hB' z
    rw [hT,hE,hE] at hz
    exact ⟨congrArg (fun u : S×X=>u.1.1) hz,
      congrArg (fun u : S×X=>u.1.2) hz,congrArg Prod.snd hz⟩
  exact ⟨B,ha',hRead,hj''⟩


set_option maxHeartbeats 1300000 in
/-- Native whole-array initial Fejér plus the literal terminal
position shear. The comparison entropy uses π_(1-c²) for position
and the original entire unit-Gaussian array, without suppressing
unchanged tags or paying for their spurious entropy. -/
theorem shear (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v))
    (P : Measure X) [IsProbabilityMeasure P] (J : X→L[ℝ]A)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) {c : ℝ} (hc : 0<1-c^2) :
    let R := (heatLaw P 1).prod (stdGaussian A)
    let S := (heatLaw P (1-c^2)).prod (stdGaussian A)
    ∃ C : (X×A)≃ᵐ(X×A),R.map C≪S ∧
      (∀ y,(C y).1=y.1+c • initialBlock F (y.1,J.adjoint y.2) ∧
        remComp J hJ (C y).2=remComp J hJ y.2 ∧
        J.adjoint (C y).2=initialBlock F (y.1,J.adjoint y.2)) ∧
      ((fun y=>llr (R.map C) S (C y)) =ᵐ[R] fun y=>
        defect F y.1 (J.adjoint y.2)+
          (logDensity P 1 y.1-logDensity P (1-c^2) (C y).1)) := by
  intro R S
  let : IsProbabilityMeasure (heatLaw P 1) := isProbabilityMeasure_heatLaw P _
  obtain ⟨B,hB,hRead,hBDef⟩ := actual F hp hsmall hF (heatLaw P 1) J hJ
  have h := VisitImpulseInitialShearRN.initial P hc J B
    (fun y=>defect F y.1 (J.adjoint y.2)) hB hBDef
  let b := fun a : A=>c • J.adjoint a
  let T := VisitPostChartTranslated.shift b (by dsimp only [b];fun_prop)
  let C := B.trans T
  refine ⟨C,h.1,?_,?_⟩
  · intro y
    obtain ⟨hx,hr,hz⟩ := hRead y
    change (B y).1+c • J.adjoint (B y).2=y.1+c • initialBlock F (y.1,J.adjoint y.2) ∧ _
    exact ⟨by rw [hx,hz],hr,hz⟩
  · apply h.2.trans
    filter_upwards with y
    change _ + (logDensity P 1 (B y).1-logDensity P (1-c^2) (C y).1)=_
    rw [(hRead y).1]

end
end ColdStartV13.VisitImpulseInitialAmbientRN
#print axioms ColdStartV13.VisitImpulseInitialAmbientRN.actual
#print axioms ColdStartV13.VisitImpulseInitialAmbientRN.shear


namespace ColdStartV13.VisitImpulseNativeLocalRN
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.LocalZeroGainRN ColdStartV13.VisitImpulseOrthogonalSlot
open ColdStartV13.VisitImpulsePhysicalCoordinateRN ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitComplementCoordinates
open scoped NNReal
noncomputable section

variable {p d n : ℕ} {q L r : ℝ}
local notation "X" => Space d
local notation "A" => ArraySpace n d

def extendByCenter {S V Z : Type*} [MeasurableSpace S] [MeasurableSpace V] [MeasurableSpace Z]
    (center : S→V) (hc : Measurable center) (J : V×Z≃ᵐV×Z)
    (hJ : ∀ z,(J z).1=z.1) : S×Z≃ᵐS×Z := by
  have hJi (z : V×Z) : (J.symm z).1=z.1 := by
    rw [←hJ (J.symm z),J.apply_symm_apply]
  refine {
    toFun := fun z=>(z.1,(J (center z.1,z.2)).2)
    invFun := fun z=>(z.1,(J.symm (center z.1,z.2)).2)
    left_inv := ?_
    right_inv := ?_
    measurable_toFun := ?_
    measurable_invFun := ?_ }
  · intro z
    refine Prod.ext rfl ?_
    change (J.symm (center z.1,(J (center z.1,z.2)).2)).2=z.2
    have h : (center z.1,(J (center z.1,z.2)).2)=J (center z.1,z.2) :=
      Prod.ext (hJ (center z.1,z.2)).symm rfl
    rw [h,J.symm_apply_apply]
  · intro z
    refine Prod.ext rfl ?_
    change (J (center z.1,(J.symm (center z.1,z.2)).2)).2=z.2
    have h : (center z.1,(J.symm (center z.1,z.2)).2)=J.symm (center z.1,z.2) :=
      Prod.ext (hJi (center z.1,z.2)).symm rfl
    rw [h,J.apply_symm_apply]
  · exact measurable_fst.prodMk (measurable_snd.comp
      (J.measurable.comp ((hc.comp measurable_fst).prodMk measurable_snd)))
  · exact measurable_fst.prodMk (measurable_snd.comp
      (J.symm.measurable.comp ((hc.comp measurable_fst).prodMk measurable_snd)))

def dependent {S : Type*} [MeasurableSpace S] (center : S→X) (hc : Measurable center)
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) :
    S×(X×X)≃ᵐS×(X×X) :=
  extendByCenter center hc (jointHomeomorph F hr hr1 u hLip hk).toMeasurableEquiv
    (fun z=>by
      change ((jointHomeomorph F hr hr1 u hLip hk) z).1=z.1
      rw [jointHomeomorph_apply])

theorem dependent_apply {S : Type*} [MeasurableSpace S] (center : S→X) (hc : Measurable center)
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1) (z : S×(X×X)) :
    dependent center hc F hr hr1 u hLip hk z=(z.1,phi0 F hr hr1 u (center z.1,z.2)) := by
  change (z.1,((jointHomeomorph F hr hr1 u hLip hk) (center z.1,z.2)).2)=_
  rw [jointHomeomorph_apply]

/-- One actual Φ⁰ clock updates only its own pair of native slots.
Its likelihood defect lives on the full physical array and reads
the actual frozen centre, not a fresh copy of a conditional fibre. -/
theorem actual (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 1 (F.force t))
    (P : Measure X) [IsProbabilityMeasure P] (i j : Fin n) (hij : i≠j) :
    let Q := pairInsertion (d:=d) i j
    let hQ := pairInsertion_unit (d:=d) i j hij
    let E := pairSideSplit (S:=X) Q hQ
    let R := P.prod (stdGaussian A)
    ∀ (center : X×Complement Q→X) (hc : Measurable center),
      let T := dependent center hc F hr hr1 u hLip hk
      let C := (E.trans T).trans E.symm
      R.map C≪R ∧
        (∀ z,E (C z)=((E z).1,phi0 F hr hr1 u (center (E z).1,(E z).2))) ∧
        ((fun z=>llr (R.map C) R (C z)) =ᵐ[R] fun z=>
          defect F hr hr1 u (center (E z).1,(E z).2)) := by
  intro Q hQ E R center hc T C
  let ν := P.prod (stdGaussian (Complement Q))
  have hν : R.map E=ν.prod (reference X) := pair_full_reference P Q hQ
  have hm := local_actual F hr hr1 u hLip hk hF ν center hc T
    (dependent_apply center hc F hr hr1 u hLip hk)
  rw [←hν] at hm
  obtain ⟨ha,hj⟩ := conjugate R R E T (fun z=>defect F hr hr1 u (center z.1,z.2)) hm.1 hm.2
  exact ⟨ha,fun z=>by simp only [C,MeasurableEquiv.trans_apply,MeasurableEquiv.apply_symm_apply,T,
    dependent_apply],hj⟩

end
end ColdStartV13.VisitImpulseNativeLocalRN
#print axioms ColdStartV13.VisitImpulseNativeLocalRN.actual


namespace ColdStartV13.VisitImpulseRawDefectOrder
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitImpulseLayerFactor
noncomputable section
variable {I S B Z : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def atRaw (lvl : I→ℕ) (center : I→Bank S I B→Z) (j : I→Z→B→ℝ)
    (i : I) (x : Bank S I B) : ℝ :=
  j i (center i (earlier lvl (lvl i) x)) (x.2 i)

def signed (lvl : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (j : I→Z→B→ℝ) : List I→Bank S I B→ℝ
  | [],_ => 0
  | i::tail,x => atRaw lvl center j i x + signed lvl center F j tail (one lvl center F i x)

omit [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- In reverse-topological order the current pair and earlier raw
centre inputs are untouched, even though already transformed
descendants may depend on this current pair. Thus j is exactly the
same function of the original tape, not just equal in distribution. -/
theorem next_raw (lvl : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (j : I→Z→B→ℝ) (i k : I) (hne : k≠i) (hlev : lvl k≤lvl i) (x : Bank S I B) :
    atRaw lvl center j k (one lvl center F i x)=atRaw lvl center j k x := by
  have he := earlier_one lvl center F i x hlev
  have hK : (one lvl center F i x).2 k=x.2 k := by simp [one,hne]
  simp only [atRaw,he,hK]

omit [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ B]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- The pointwise original-tape telescope for a distinct descending
node list. This justifies testing each j on the actual raw fibre,
not conditioning on transformed descendants of its own input. -/
theorem telescope_raw (lvl : I→ℕ) (center : I→Bank S I B→Z) (F : I→Z→B→B)
    (j : I→Z→B→ℝ) (nodes : List I) (hN : nodes.Nodup)
    (hL : nodes.Pairwise (fun i k=>lvl k≤lvl i)) (x : Bank S I B) :
    signed lvl center F j nodes x = (nodes.map fun i=>atRaw lvl center j i x).sum := by
  induction nodes generalizing x with
  | nil => rfl
  | cons i tail ih =>
      have hN' := List.nodup_cons.mp hN
      have hL' := List.pairwise_cons.mp hL
      rw [signed,ih hN'.2 hL'.2,List.map_cons,List.sum_cons]
      congr 1
      apply congrArg List.sum
      refine List.map_congr_left ?_
      intro k hk
      have hne : k≠i := fun he=>hN'.1 (he ▸ hk)
      exact next_raw lvl center F j i k hne (hL'.1 k hk) x


/-- Canonical finite enumeration, descending by actual raw ancestor
depth (ties use any fixed order). Siblings never overwrite one
another's inputs. -/
def descending (lvl : I→ℕ) : List I :=
  (List.ofFn (Fintype.equivFin I).symm).mergeSort (fun i k=>decide (lvl k≤lvl i))

omit [DecidableEq I] in
theorem descending_correct (lvl : I→ℕ) :
    let l := descending lvl
    l.Nodup ∧ l.Pairwise (fun i k=>lvl k≤lvl i) ∧ ∀ i,i∈l := by
  intro l
  let a := List.ofFn (Fintype.equivFin I).symm
  let le := fun i k=>decide (lvl k≤lvl i)
  have hm : l.Perm a := List.mergeSort_perm a le
  have ha : a.Nodup := List.nodup_ofFn_ofInjective (Fintype.equivFin I).symm.injective
  have hL : (a.mergeSort le).Pairwise (fun i k=>le i k=true) := List.pairwise_mergeSort (le:=le)
    (fun i j k hij hjk=>by
      change decide (lvl j≤lvl i)=true at hij
      change decide (lvl k≤lvl j)=true at hjk
      simp only [decide_eq_true_eq] at hij hjk
      exact decide_eq_true (le_trans hjk hij))
    (fun i k=>by
      change (decide (lvl k≤lvl i) || decide (lvl i≤lvl k))=true
      rcases le_total (lvl k) (lvl i) with h|h
      · simp [h]
      · simp [h]) a
  refine ⟨hm.nodup_iff.mpr ha,?_,?_⟩
  · change (a.mergeSort le).Pairwise (fun i k=>lvl k≤lvl i)
    simpa only [le,decide_eq_true_eq] using hL
  · intro i
    apply hm.mem_iff.mpr
    exact List.mem_ofFn.mpr ⟨Fintype.equivFin I i,(Fintype.equivFin I).symm_apply_apply i⟩

end
end ColdStartV13.VisitImpulseRawDefectOrder
#print axioms ColdStartV13.VisitImpulseRawDefectOrder.telescope_raw
#print axioms ColdStartV13.VisitImpulseRawDefectOrder.descending_correct


namespace ColdStartV13.VisitImpulseOrderedRN
open MeasureTheory
open ColdStartV13.VisitImpulseEntropyChain
noncomputable section
variable {I Ω : Type*} [MeasurableSpace Ω]

/-- A true native list telescope: each future local log defect is
unchanged while an already processed descendant row is written.
Hence its integrability is needed only on the actual incoming raw
law. The RN identity still tests the actual full ambient reference. -/
theorem valid_of_raw (R P : Measure Ω) (level : I→ℕ)
    (C : I→Ω≃ᵐΩ) (j : I→Ω→ℝ)
    (hj : ∀ i,Measurable (j i))
    (hA : ∀ i,(R.map (C i))≪R)
    (hRN : ∀ i,(fun z=>llr (R.map (C i)) R (C i z))=ᵐ[R] j i)
    (hKeep : ∀ i k,k≠i→level k≤level i→∀ z, j k (C i z)=j k z)
    (nodes : List I) (hN : nodes.Nodup)
    (hL : nodes.Pairwise (fun i k=>level k≤level i))
    (hI : ∀ i∈nodes,Integrable (j i) P) :
    valid R P (nodes.map fun i=>(C i,j i)) := by
  induction nodes generalizing P with
  | nil => trivial
  | cons i nodes ih =>
      have hN' := List.nodup_cons.mp hN
      have hL' := List.pairwise_cons.mp hL
      refine ⟨hA i,hRN i,hI i (by simp),?_⟩
      refine ih (P.map (C i)) hN'.2 hL'.2 (fun k hk=>?_ )
      have hki : k≠i := fun he=>hN'.1 (he ▸ hk)
      apply (integrable_map_measure (hj k).aestronglyMeasurable (C i).measurable.aemeasurable).2
      refine (hI k (List.mem_cons_of_mem i hk)).congr ?_
      exact ae_of_all _ (fun z=>(hKeep i k hki (hL'.1 k hk) z).symm)

/-- Root X and Z remain exactly unchanged throughout the local
list. The final changed-reference root j therefore also retains
its original raw expectation and integrability. -/
theorem terminal_raw (P : Measure Ω) (C : I→Ω≃ᵐΩ)
    (j : I→Ω→ℝ) (nodes : List I) (r : Ω→ℝ) (hr : Measurable r)
    (hKeep : ∀ i∈nodes,∀ z,r (C i z)=r z) :
    let T := run (nodes.map fun i=>(C i,j i))
    (∀ z,r (T z)=r z) ∧ (Integrable r (P.map T)↔Integrable r P) ∧
      (∫ z,r z ∂P.map T)=∫ z,r z ∂P := by
  intro T
  have hEq (z : Ω) : r (T z)=r z := by
    dsimp only [T]
    induction nodes generalizing z with
    | nil => rfl
    | cons i rest ih =>
        have hrest := ih (fun k hk=>hKeep k (List.mem_cons_of_mem i hk)) (C i z)
        change r (run (rest.map fun k=>(C k,j k)) (C i z))=r z
        rw [hrest,hKeep i (List.mem_cons_self)]
  have hT := run_measurable (nodes.map fun i=>(C i,j i))
  refine ⟨hEq,?_,?_⟩
  · rw [integrable_map_measure hr.aestronglyMeasurable hT.aemeasurable]
    change Integrable (r ∘ T) P ↔ Integrable r P
    rw [show r ∘ T=r from funext hEq]
  · rw [integral_map hT.aemeasurable hr.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hEq)


/-- The native entropy tape accounts for each physical j once on
the original raw law. No alleged invariance of conditional laws
given already-written descendants is used. -/
theorem defect_raw (level : I→ℕ) (C : I→Ω≃ᵐΩ) (j : I→Ω→ℝ)
    (hKeep : ∀ i k,k≠i→level k≤level i→∀ z,j k (C i z)=j k z)
    (nodes : List I) (hN : nodes.Nodup)
    (hL : nodes.Pairwise (fun i k=>level k≤level i)) :
    ∀ z,defect (nodes.map fun i=>(C i,j i)) z=(nodes.map fun i=>j i z).sum := by
  induction nodes with
  | nil =>
      intro z
      rfl
  | cons i rest ih =>
      intro z
      have hN' := List.nodup_cons.mp hN
      have hL' := List.pairwise_cons.mp hL
      change j i z+defect (rest.map fun k=>(C k,j k)) (C i z)=_
      rw [ih hN'.2 hL'.2,List.map_cons,List.sum_cons]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      exact hKeep i k (fun h=>hN'.1 (h ▸ hk)) (hL'.1 k hk) z

/-- Original full array entropy projection with genuine incoming
log defects on their physical raw tape. The input reference R and
changed-position reference S must be the ones that each certified
RN witness actually uses. -/
theorem read_original {Y : Type*} [MeasurableSpace Y]
    (P R S : Measure Ω) (RY : Measure Y) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S] [IsProbabilityMeasure RY]
    (hAC : P≪R) (hI₀ : Integrable (llr P R) P)
    (level : I→ℕ) (C : I→Ω≃ᵐΩ) (j : I→Ω→ℝ)
    (hj : ∀ i,Measurable (j i)) (hA : ∀ i,(R.map (C i))≪R)
    (hRN : ∀ i,(fun z=>llr (R.map (C i)) R (C i z))=ᵐ[R] j i)
    (hKeep : ∀ i k,k≠i→level k≤level i→∀ z,j k (C i z)=j k z)
    (nodes : List I) (hN : nodes.Nodup) (hL : nodes.Pairwise (fun i k=>level k≤level i))
    (hI : ∀ i∈nodes,Integrable (j i) P)
    (B : Ω≃ᵐΩ) (hB : R.map B≪S) (jB : Ω→ℝ)
    (hjB : Measurable jB) (hI₁ : Integrable jB P)
    (hBDef : (fun x=>llr (R.map B) S (B x)) =ᵐ[R] jB)
    (hKeepB : ∀ i∈nodes,∀ z,jB (C i z)=jB z)
    (read : Ω→Y) (hr : Measurable read) (hread : S.map read=RY) :
    let T := run (nodes.map fun i=>(C i,j i))
    let Q := (P.map (B ∘ T)).map read
    InformationTheory.klDiv Q RY≠⊤ ∧
    (InformationTheory.klDiv Q RY).toReal-(InformationTheory.klDiv P R).toReal≤
      ∫ z,(nodes.map fun i=>j i z).sum + jB z ∂P := by
  intro T Q
  have hValid := valid_of_raw R P level C j hj hA hRN hKeep nodes hN hL hI
  obtain ⟨hEq,hInt,_hMean⟩ := terminal_raw P C j nodes jB hjB hKeepB
  obtain ⟨hFin,hBound⟩ := read_terminal P R S (nodes.map fun i=>(C i,j i)) hAC hI₀
    hValid B hB jB hBDef (hInt.mpr hI₁) read hr
  rw [hread] at hFin hBound
  have hBnd : (InformationTheory.klDiv Q RY).toReal - (InformationTheory.klDiv P R).toReal ≤
      ∫ z,defect (nodes.map fun i=>(C i,j i)) z+jB (T z) ∂P := by
    have hh := sub_le_iff_le_add.mpr (hBound.trans_eq (add_comm _ _))
    exact hh
  refine ⟨hFin,hBnd.trans_eq ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  rw [defect_raw level C j hKeep nodes hN hL,hEq]

end
end ColdStartV13.VisitImpulseOrderedRN
#print axioms ColdStartV13.VisitImpulseOrderedRN.valid_of_raw
#print axioms ColdStartV13.VisitImpulseOrderedRN.terminal_raw
#print axioms ColdStartV13.VisitImpulseOrderedRN.read_original


namespace ColdStartV13.VisitImpulseRawLogIntegrable
open Set MeasureTheory Metric ContinuousLinearMap
open ColdStartV13.VisitImpulseClockTame ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.LocalZeroGainRN
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.ComparisonTableTree ColdStartV13.ExactLMCMixing ColdStartV13.GibbsCurvature
open scoped NNReal
noncomputable section
open private det_positive from ColdStartV13.LocalZeroGainRN

variable {A X S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S]

/-- The uniform fibre Jacobian log bound follows from the original
near-identity contraction. Its use below is only qualitative, never
charged to the dimension-free hhat cross term. -/
theorem logdet {k : ℝ} (hk₀ : 0≤k) (hk : k<1) :
    ∃ C≥(0:ℝ),∀ D : A→L[ℝ]A,‖D‖≤k→ |Real.log ((1-D).det)|≤C := by
  let U := fun D : A→L[ℝ]A=>Real.log ((1-D).det)
  have hD : Continuous (fun D : A→L[ℝ]A=>(1-D).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.sub continuous_id)
  have hp (D : A→L[ℝ]A) (h : D∈closedBall (0:A→L[ℝ]A) k) : 0<(1-D).det :=
    det_positive D ((mem_closedBall_zero_iff.mp h).trans_lt hk)
  have hC : ContinuousOn U (closedBall (0:A→L[ℝ]A) k) :=
    hD.continuousOn.log (fun D h=>(hp D h).ne')
  obtain ⟨D,hD,hMax⟩ := (isCompact_closedBall (0:A→L[ℝ]A) k).exists_isMaxOn
    ⟨0,mem_closedBall_self hk₀⟩ hC.abs
  exact ⟨|U D|,abs_nonneg _,fun d hd=>hMax (mem_closedBall_zero_iff.mpr hd)⟩

variable {p : ℕ} {q L r : ℝ}

/-- The genuine local defect is integrable on the unchanged original
array for the actual Lipschitz raw centre and routed pair. No bound
on conditional moments is imposed. -/
theorem local_raw {μ : Measure S} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : ℝ≥0}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v))
    (Z : S→X×(X×X)) (hZ : Measurable Z) {M : ℝ} (hM : 0≤M)
    (hG : ∀ z,‖Z z‖≤M*(1+‖z‖)) :
    Integrable (fun z=>defect F hr hr1 u (Z z)) μ := by
  obtain ⟨B,hB,hDet⟩ := logdet (A:=X×X) k.coe_nonneg (by exact_mod_cast hk)
  let Φ := phi0 F hr hr1 u
  have hP : LipschitzWith 1 (Prod.snd : X×(X×X)→X×X) := by
    refine (ContinuousLinearMap.snd ℝ X (X×X)).lipschitzWith.weaken ?_
    apply NNReal.coe_le_coe.mp
    change ‖ContinuousLinearMap.snd ℝ X (X×X)‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z.2‖≤1*‖z‖
    simpa only [one_mul] using norm_snd_le z
  have hΦ : LipschitzWith (1+k) Φ := hP.sub hLip
  have hΦD : Differentiable ℝ Φ :=
    (contDiff_snd.sub (correction_contDiff F hr hr1 u hF one_ne_zero)).differentiable one_ne_zero
  let M' := (1+(k:ℝ))*M+‖Φ 0‖
  have hM' : 0≤M' := by dsimp [M']; positivity
  have hOut (z : S) : ‖Φ (Z z)‖≤M'*(1+‖z‖) := by
    have h := hΦ.norm_sub_le (Z z) 0
    rw [sub_zero] at h
    have he := (norm_add_le (Φ (Z z)-Φ 0) (Φ 0))
    rw [sub_add_cancel] at he
    calc
      _ ≤ ‖Φ (Z z)-Φ 0‖+‖Φ 0‖ := he
      _ ≤ (1+(k:ℝ))*‖Z z‖+‖Φ 0‖ := by
        push_cast at h
        exact add_le_add h le_rfl
      _ ≤ (1+(k:ℝ))*(M*(1+‖z‖))+‖Φ 0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hG z) (by positivity)) le_rfl
      _ = ((1+(k:ℝ))*M)*(1+‖z‖)+‖Φ 0‖ := by ring
      _ ≤ ((1+(k:ℝ))*M)*(1+‖z‖)+‖Φ 0‖*(1+‖z‖) := by
        have hh : ‖Φ 0‖≤‖Φ 0‖*(1+‖z‖) :=
          le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg z))
        exact add_le_add le_rfl hh
      _ = _ := by dsimp [M']; ring
  have ref_bound (x : X×X) : |referencePotential x|≤‖x‖^2 := by
    change |(1/2:ℝ)*‖x.1‖^2+(1/2:ℝ)*‖x.2‖^2|≤_
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2,
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2]
  have hD (z : S) : |Real.log (jac F hr hr1 u (Z z)).det|≤B := by
    rw [jac_slice F hr hr1 u hΦD]
    let x := (Z z).1
    let b := (Z z).2
    let g := fun y : X×X=>correction F hr hr1 u (x,y)
    have hIn : HasFDerivAt (fun y : X×X=>(x,y))
        (ContinuousLinearMap.inr ℝ X (X×X)) b := hasFDerivAt_prodMk_right x b
    have hg : DifferentiableAt ℝ g b :=
      ((correction_contDiff F hr hr1 u hF one_ne_zero).differentiable one_ne_zero (x,b)).comp b
        hIn.differentiableAt
    have hL : LipschitzWith k g :=
      ((hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id))).weaken (by simp)
    have hDg : ‖fderiv ℝ g b‖≤k := hg.hasFDerivAt.le_of_lipschitz hL
    have he : fderiv ℝ (fun y=>Φ (x,y)) b=1-fderiv ℝ g b :=
      ((hasFDerivAt_id b).sub hg.hasFDerivAt).fderiv
    change |Real.log (fderiv ℝ (fun y=>Φ (x,y)) b).det|≤B
    simpa only [he] using hDet (fderiv ℝ g b) hDg
  have hPoint (z : S) : |defect F hr hr1 u (Z z)|≤(M^2+(M')^2)*(1+‖z‖)^2+B := by
    have hRaw := (norm_snd_le (Z z)).trans (hG z)
    have h₁ := (ref_bound (Z z).2).trans (pow_le_pow_left₀ (norm_nonneg _) hRaw 2)
    have h₂ := (ref_bound (Φ (Z z))).trans (pow_le_pow_left₀ (norm_nonneg _) (hOut z) 2)
    rw [mul_pow] at h₁ h₂
    unfold defect
    rw [logReferenceDensity_eq,logReferenceDensity_eq]
    have he : -referencePotential (Z z).2-2*Real.log (partition (quadratic (E:=X) 1)) -
      (-referencePotential (Φ (Z z))-2*Real.log (partition (quadratic (E:=X) 1))) =
      referencePotential (Φ (Z z))-referencePotential (Z z).2 := by ring
    rw [he]
    have hSub (a b : ℝ) : |a-b|≤|a|+|b| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
    exact ((hSub _ _).trans (add_le_add (hSub _ _) (hD z))).trans
      (by nlinarith only [h₁,h₂])
  refine (((quadraticMoment' hμ).const_mul (M^2+(M')^2)).add (integrable_const B)).mono'
    ((defect_measurable F hr hr1 u hF).comp hZ).aestronglyMeasurable ?_
  exact ae_of_all _ hPoint

end
end ColdStartV13.VisitImpulseRawLogIntegrable
#print axioms ColdStartV13.VisitImpulseRawLogIntegrable.logdet
#print axioms ColdStartV13.VisitImpulseRawLogIntegrable.local_raw


namespace ColdStartV13.VisitImpulseFrozenPhysicalCenter
open MeasureTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitImpulseOrthogonalSlot ColdStartV13.VisitComplementCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "n" => M p h

theorem slot_pair_not_eq (w : N p h) :
    slot (some (.inl w))≠slot (some (.inr w)) := by
  intro he
  have h := slot_inj he
  cases h

/-- Erasing the current physical W,G pair does not change a single
one of the earlier raw blocks on which the original centre depends. -/
theorem earlier_add (level : N p h→ℕ) (w : N p h) (z : State d n)
    (b : WithLp 2 (X×X)) :
    let i := slot (some (.inl w))
    let j := slot (some (.inr w))
    earlier level (level w) (pack p h d (z.1,z.2+pairInsertion i j b)) =
      earlier level (level w) (pack p h d z) := by
  intro i j
  have hSlot (k : Fin n) (hi : k≠i) (hj : k≠j) :
      readBlock k (pairInsertion i j b)=0 := by
    change readBlock k (lift (basis i) b.ofLp.1+lift (basis j) b.ofLp.2)=0
    simp only [map_add,block_lift,hi,hj,ite_false,add_zero]
  have hEq (k : Ix p h) (hi : slot k≠i) (hj : slot k≠j) :
      getRow k (z.1,z.2+pairInsertion i j b)=getRow k z := by
    change readBlock (slot k) (z.2+pairInsertion i j b)=readBlock (slot k) z.2
    rw [map_add,hSlot _ hi hj,add_zero]
  have hN : getRow none (z.1,z.2+pairInsertion i j b)=getRow none z :=
    hEq none (fun he=>by cases slot_inj he) (fun he=>by cases slot_inj he)
  refine Prod.ext (Prod.ext rfl hN) ?_
  funext v
  by_cases hv : level v <level w
  · have hn : v≠w := fun he=>hv.ne (congrArg level he)
    simp only [earlier,hv,ite_true]
    refine Prod.ext (hEq (some (.inl v)) ?_ ?_) (hEq (some (.inr v)) ?_ ?_)
    · intro he; exact hn (Sum.inl.inj (Option.some.inj (slot_inj he)))
    · intro he; cases slot_inj he
    · intro he; cases slot_inj he
    · intro he; exact hn (Sum.inr.inj (Option.some.inj (slot_inj he)))
  · simp [earlier,hv]

/-- The side in the actual conditional RN includes position, the
entire inactive bank, and every earlier active block. This exact
renderer recovers the raw centre from that side alone. -/
theorem actual {Z : Type*} [MeasurableSpace Z] (level : N p h→ℕ) (w : N p h)
    (center : B p h d→Z) (hc : Measurable (center ∘ earlier level (level w) ∘ pack p h d)) :
    let i := slot (some (.inl w))
    let j := slot (some (.inr w))
    let Q := pairInsertion (d:=d) i j
    let hQ := pairInsertion_unit (d:=d) i j (slot_pair_not_eq w)
    let E := pairSideSplit (S:=X) Q hQ
    ∃ c : X×Complement Q→Z, Measurable c ∧ ∀ z,
      c (E z).1=center (earlier level (level w) (pack p h d z)) := by
  intro i j Q hQ E
  let c := fun z=>center (earlier level (level w) (pack p h d (E.symm (z,(0,0)))))
  refine ⟨c,hc.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const)),?_⟩
  intro z
  let b := -(Q.adjoint z.2)
  let t := (z.1,z.2+Q b)
  have hE : E t=((E z).1,(0,0)) := by
    have he := split_add Q hQ z.2 b
    change let e := split Q hQ (z.2+Q b)
      ((z.1,e.1),e.2.ofLp)=_
    dsimp
    rw [he]
    have hb : Q.adjoint z.2+b=0 := add_neg_cancel _
    rw [hb]
    rfl
  have ht : E.symm ((E z).1,(0,0))=t := by rw [←hE,E.symm_apply_apply]
  dsimp only [c]
  rw [ht]
  exact congrArg center (earlier_add level w z b)

end
end ColdStartV13.VisitImpulseFrozenPhysicalCenter
#print axioms ColdStartV13.VisitImpulseFrozenPhysicalCenter.actual


namespace ColdStartV13.VisitImpulseNativeLocalMatch
open MeasureTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseOrthogonalSlot
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitImpulseLayerFactor ColdStartV13.VisitImpulsePhysicalTreeFactor
noncomputable section

variable {p h d : ℕ}
local notation "X" => Space d
local notation "m" => M p h
local notation "A" => ArraySpace m d

/-- Exact matched ambient update under the physically read pair.
This operation leaves position and all other slots untouched. -/
theorem replace_pair (i j : Fin m) (hij : i≠j) (z : State d m) (W : X×X) :
    let Q := pairInsertion (d:=d) i j
    let hQ := pairInsertion_unit (d:=d) i j hij
    let E := pairSideSplit (S:=X) Q hQ
    let v := WithLp.toLp 2 W-Q.adjoint z.2
    let t : State d m := (z.1,z.2+Q v)
    E.symm ((E z).1,W)=t ∧
      (peek i t,peek j t)=W ∧
      ∀ k,k≠i→k≠j→peek k t=peek k z := by
  intro Q hQ E v t
  have hS := split_add Q hQ z.2 v
  have hv : Q.adjoint z.2+v=WithLp.toLp 2 W := by dsimp only [v];abel
  rw [hv] at hS
  have he : E t=((E z).1,W) := by
    change ((z.1,(split Q hQ (z.2+Q v)).1),(split Q hQ (z.2+Q v)).2.ofLp)=_
    rw [hS]
    rfl
  have hp : Q.adjoint t.2=WithLp.toLp 2 W := by
    have h := congrArg Prod.snd hS
    change Q.adjoint (z.2+Q v)=WithLp.toLp 2 W at h
    exact h
  have hRead : (peek i t,peek j t)=W := by
    have h := pairInsertion_read (d:=d) i j t.2
    rw [show pairInsertion (d:=d) i j=Q from rfl,hp] at h
    exact h.symm
  refine ⟨?_,hRead,?_⟩
  · rw [←he,E.symm_apply_apply]
  · intro k hi hj
    have hzero : readBlock k (Q v)=0 := by
      change readBlock k (lift (basis i) v.ofLp.1+lift (basis j) v.ofLp.2)=0
      simp only [map_add,block_lift,hi,hj,ite_false,add_zero]
    change readBlock k (z.2+Q v)=readBlock k z.2
    rw [map_add,hzero,add_zero]

/-- Join the exact orthogonally delivered row with the true native
bank step. Equality is of the full ambient state, not just of the
two observations or a projected law. -/
theorem native_match {Z : Type*} (level : N p h→ℕ) (center : N p h→B p h d→Z)
    (F : N p h→Z→(X×X)≃(X×X)) (w : N p h) (z : State d m) :
    let i := slot (some (.inl w))
    let j := slot (some (.inr w))
    let hij : i≠j := fun he=>by cases slot_inj he
    let E := pairSideSplit (S:=X) (pairInsertion (d:=d) i j) (pairInsertion_unit (d:=d) i j hij)
    let y := pack p h d z
    let W := F w (center w (earlier level (level w) y)) (y.2 w)
    native (VisitImpulseLayerFactor.equiv level center F w) z=E.symm ((E z).1,W) := by
  intro i j hij E y W
  let T := native (VisitImpulseLayerFactor.equiv level center F w) z
  obtain ⟨ha,hb,hc⟩ := one_read level center F w z
  obtain ⟨he,hQ,hK⟩ := replace_pair i j hij z W
  rw [he]
  refine Prod.ext ha ?_
  apply PiLp.ext
  intro a
  have hRead (k : Fin m) : readBlock k T.2 =
      readBlock k (z.2+pairInsertion i j (WithLp.toLp 2 W-(pairInsertion i j).adjoint z.2)) := by
    by_cases hki : k=i
    · subst k
      exact (congrArg Prod.fst hb).trans (congrArg Prod.fst hQ).symm
    · by_cases hkj : k=j
      · subst k
        exact (congrArg Prod.snd hb).trans (congrArg Prod.snd hQ).symm
      · exact (hc k hki hkj).trans (hK k hki hkj).symm
  exact congrArg (fun v : X=>v a.2) (hRead a.1)

end
end ColdStartV13.VisitImpulseNativeLocalMatch
#print axioms ColdStartV13.VisitImpulseNativeLocalMatch.replace_pair
#print axioms ColdStartV13.VisitImpulseNativeLocalMatch.native_match


namespace ColdStartV13.VisitImpulseActualAllBank
open Set
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitGrid ColdStartV13.GibbsCurvature
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.GainActualForwardClock
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.LocalZeroGainBlock
noncomputable section
set_option maxHeartbeats 1200000

/-- Expose the true all-visits certificate with its original raw
ancestor renderer and literal individual Φ¹⁰ fibres. The latter is
needed to supply signed RN steps, not just an existential C³ bank
chart with matching terminal values. -/
theorem actual {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀x,U x₀≤U x)
    (depth : ℕ) (hd : depth≤K) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let rad := fun w : N p depth=>radius (Precision.q A K) w.val.2.1 (rayPath w.val)
    let hb := fun w : N p depth=>radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    ∃ center : N p depth→B p depth d→Space d,
      ∃ f : N p depth→Space d→(Space d×Space d)≃(Space d×Space d),
        (∀ w,ContDiff ℝ 3 (center w) ∧
          LipschitzWith (VisitTerminalCenterBudget.lg (level w)) (center w)) ∧
        (∀ w z,center w (earlier level (level w) z)=center w z) ∧
        (∀ w,ContDiff ℝ 3 (fun z : Space d×(Space d×Space d)=>f w z.1 z.2)) ∧
        (∀ w,ContDiff ℝ 3 (fun z : Space d×(Space d×Space d)=>(f w z.1).symm z.2)) ∧
        (∀ w x z,f w x z=phi0 F (r:=rad w) (hb w).1 (hb w).2 1 (x,z)) ∧
        (∀ w g₁ g₂ (z : Input p (depth+1) d),
          center w (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z) ∧
        ∀ g₁ g₂ (z : Input p (depth+1) d) w,
          (full level center f depth (source g₁ g₂ z)).2 w =
            actualLocalReadout F g₁ g₂ w.val zeroGain z := by
  intro p F rad hb
  have center_exists (w : N p depth) : ∃ C : B p depth d→Space d,
      (ContDiff ℝ 3 C ∧ LipschitzWith (VisitTerminalCenterBudget.lg (level w)) C) ∧
      (∀ z,C (earlier level (level w) z)=C z) ∧
      ∀ g₁ g₂ (z : Input p (depth+1) d),
      C (earlier level (level w) (source g₁ g₂ z))=centerRay F g₁ g₂ w.val z := by
    let l := rayPath w.val
    let i := w.val.2.1
    have hL : l.length=level w := by simp [l,rayPath,level]
    have hl : l.length≤depth := hL ▸ w.property.1.le
    obtain ⟨C,hC,hP,hErase,hCraw⟩ := VisitTerminalRawCenter.actual hA hK hdy hCut
      hk hSC hU hLip x₀ hmode depth hd i w.property.2 l hl
    refine ⟨C,⟨hC,by rw [←hL]; exact hP.lip⟩,hErase (level w) (le_of_eq hL),?_⟩
    intro g₁ g₂ z
    rw [hErase (level w) (le_of_eq hL),hCraw]
    rfl
  choose center hCenter hErase hCR using center_exists
  have each (w : N p depth) := actual_local_block_diffeomorphism_three_price hA hK hdy hCut
    hk hSC hU hLip x₀ hmode w.val zeroGain
  choose f hFit hLiteral hD hI _hP using each
  refine ⟨center,f,hCenter,hErase,hD,hI,?_,hCR,?_⟩
  · intro w x z
    rw [hLiteral w,phi0_eq,zeroRowW_eq,zeroRowG_eq]
    rfl
  · intro g₁ g₂ z w
    rw [every_row]
    simp only [show level w<depth from w.property.1,ite_true,hCR]
    exact (hFit w g₁ g₂ z).symm
end
end ColdStartV13.VisitImpulseActualAllBank
#print axioms ColdStartV13.VisitImpulseActualAllBank.actual


namespace ColdStartV13.VisitImpulseTreeRNPlan
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitImpulseEntropyChain ColdStartV13.VisitImpulseRawDefectOrder
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseFrozenPhysicalCenter
open ColdStartV13.VisitImpulseOrderedRN ColdStartV13.VisitImpulseOrthogonalSlot
open ColdStartV13.VisitImpulseNativeLocalMatch ColdStartV13.VisitImpulseNativeLocalRN
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseLayerFactor ColdStartV13.VisitImpulseRawLogIntegrable
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ExponentialSquareMoment
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1400000

variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "T" => State d (M p h)
local notation "Node" => N p h

/-- Actual all-local tape with exact whole-array signed RN for every
node, packaged into a registered finite reverse-topological entropy
telescope. Current-node defects are charged only on the actual raw
input, under its verified exponential-square moment. -/
theorem actual (F₀ : Frame p q L X) (radius : Node→ℝ)
    (hr : ∀ w,0<radius w) (hr₁ : ∀ w,radius w≤1)
    (hF₀ : ∀ u : ℝ,0<u→u≤1→ContDiff ℝ 1 (F₀.force u))
    (center : Node→B p h d→X) (hCenter : ∀ w,∃ k : ℝ≥0,LipschitzWith k (center w))
    (hErase : ∀ w z,center w (earlier level (level w) z)=center w z)
    (f : Node→X→(X×X)≃(X×X))
    (hLiteral : ∀ w x z,f w x z=phi0 F₀ (hr w) (hr₁ w) 1 (x,z))
    {k : ℝ≥0} (hk : k<1) (hLip : ∀ w,LipschitzWith k (correction F₀ (hr w) (hr₁ w) 1))
    (P : Measure X) [IsProbabilityMeasure P]
    (μ : Measure T) [IsProbabilityMeasure μ] (hμ : HasMoment μ) :
    let R := P.prod (stdGaussian (ArraySpace (M p h) d))
    let nodes := descending (I:=Node) level
    let j := fun w z=>VisitImpulsePhysicalFibreDefect.defect F₀ (hr w) (hr₁ w) 1
      (center w (earlier level (level w) (pack p h d z)),(pack p h d z).2 w)
    ∃ steps : List (Step T),valid R μ steps ∧
      run steps=native (full level center f h) ∧
      ∀ z,defect steps z=(nodes.map fun w=>j w z).sum := by
  intro R nodes j
  obtain ⟨hN,hLevel,hAll⟩ := descending_correct (I:=Node) level
  have hLQ (w : Node) : ∃ K : ℝ≥0,LipschitzWith K (fun z : T=>
      (center w (earlier level (level w) (pack p h d z)),(pack p h d z).2 w)) := by
    obtain ⟨K,hK⟩ := hCenter w
    let Xread := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Node=>X×X) w).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (pack p h d))
    have he : (fun z : T=>(center w (earlier level (level w) (pack p h d z)),(pack p h d z).2 w)) =
        fun z=>(center w (pack p h d z),Xread z) := by funext z; rw [hErase]; rfl
    rw [he]
    exact ⟨_,(hK.comp (pack p h d).lipschitzWith).prodMk Xread.lipschitzWith⟩
  have hj (w : Node) : Measurable (j w) := by
    obtain ⟨K,hK⟩ := hLQ w
    exact (defect_measurable F₀ (hr w) (hr₁ w) 1 hF₀).comp hK.continuous.measurable
  have hjI (w : Node) : Integrable (j w) μ := by
    let Z := fun z : T=>(center w (earlier level (level w) (pack p h d z)),(pack p h d z).2 w)
    obtain ⟨K,hK⟩ := hLQ w
    let M := (K:ℝ)+‖Z 0‖
    have hG (z : T) : ‖Z z‖≤M*(1+‖z‖) := by
      have hg := hK.norm_sub_le z 0
      rw [sub_zero] at hg
      have hx := norm_add_le (Z z-Z 0) (Z 0)
      rw [sub_add_cancel] at hx
      change ‖Z z-Z 0‖≤(K:ℝ)*‖z‖ at hg
      calc
        _ ≤ ‖Z z-Z 0‖+‖Z 0‖ := hx
        _ ≤ (K:ℝ)*‖z‖+‖Z 0‖ := add_le_add hg le_rfl
        _ ≤ ((K:ℝ)*‖z‖+‖Z 0‖)+((K:ℝ)+‖Z 0‖*‖z‖) :=
          le_add_of_nonneg_right (by positivity)
        _ = M*(1+‖z‖) := by dsimp only [M];ring
    exact local_raw hμ F₀ (hr w) (hr₁ w) 1 (hLip w) hk hF₀ Z
      hK.continuous.measurable (by positivity) hG
  have each (w : Node) : ∃ C : T≃ᵐT,
      R.map C≪R ∧ ((fun z=>llr (R.map C) R (C z))=ᵐ[R] j w) ∧
      ∀ z,C z=native (VisitImpulseLayerFactor.equiv level center f w) z := by
    let i := slot (some (.inl w))
    let l := slot (some (.inr w))
    let ne : i≠l := slot_pair_not_eq w
    let Q := pairInsertion (d:=d) i l
    let hQ := pairInsertion_unit (d:=d) i l ne
    let E := pairSideSplit (S:=X) Q hQ
    obtain ⟨c,hc,hcE⟩ := VisitImpulseFrozenPhysicalCenter.actual level w (center w) (by
      obtain ⟨M,hM⟩ := hCenter w
      have hcenter_eq : center w ∘ earlier level (level w) ∘ pack p h d =
          center w ∘ pack p h d := by funext z; exact hErase w _
      rw [hcenter_eq]
      exact (hM.continuous.comp (pack p h d).continuous).measurable)
    obtain ⟨ha,hT,hJ⟩ := VisitImpulseNativeLocalRN.actual F₀ (hr w) (hr₁ w) 1 (hLip w) hk hF₀ P i l ne c hc
    let S := VisitImpulseNativeLocalRN.dependent c hc F₀ (hr w) (hr₁ w) 1 (hLip w) hk
    let C := (E.trans S).trans E.symm
    have hrw (z : T) : (E z).2=(pack p h d z).2 w :=
      pairInsertion_read (d:=d) i l z.2
    have hArg (z : T) : (c (E z).1,(E z).2)=
        (center w (earlier level (level w) (pack p h d z)),(pack p h d z).2 w) :=
      Prod.ext (hcE z) (hrw z)
    refine ⟨C,ha,hJ.trans (ae_of_all _ (fun z=>congrArg _ (hArg z))),?_⟩
    intro z
    have HM := native_match level center f w z
    have he := hT z
    change E (C z)=((E z).1,phi0 F₀ (hr w) (hr₁ w) 1 (c (E z).1,(E z).2)) at he
    apply E.injective
    rw [he,HM,E.apply_symm_apply,hArg z,hLiteral w]
  choose C hAC hRN hC using each
  have hPack (w : Node) (z : T) : pack p h d (C w z)=VisitImpulseLayerFactor.one level center (fun i a b=>f i a b) w (pack p h d z) := by
    rw [hC]
    exact VisitTraceExtension.read_replace _ _ (right_inv p h d) _ _
  have hKeep (i w : Node) (hn : w≠i) (hle : level w≤level i) (z : T) : j w (C i z)=j w z := by
    change atRaw level center (fun w x b=>VisitImpulsePhysicalFibreDefect.defect F₀
      (hr w) (hr₁ w) 1 (x,b)) w (pack p h d (C i z)) =
      atRaw level center (fun w x b=>VisitImpulsePhysicalFibreDefect.defect F₀
      (hr w) (hr₁ w) 1 (x,b)) w (pack p h d z)
    rw [hPack]
    exact next_raw level center (fun i a b=>f i a b) _ i w hn hle _
  let steps := nodes.map (fun w=>(C w,j w))
  have hValid : valid R μ steps :=
    valid_of_raw R μ level C j hj hAC hRN hKeep nodes hN hLevel (fun w _=>hjI w)
  have hRun (l : List Node) (z : T) :
      run (l.map fun w=>(C w,j w)) z=
        z+fill p h d (VisitImpulseLayerFactor.seq level center (fun i a b=>f i a b) l (pack p h d z)-pack p h d z) := by
    induction l generalizing z with
    | nil =>
        change z = z + fill p h d (pack p h d z-pack p h d z)
        rw [sub_self,map_zero,add_zero]
    | cons w l ih =>
        let J := VisitImpulseLayerFactor.one level center (fun i a b=>f i a b) w (pack p h d z)
        change run (l.map fun k=>(C k,j k)) (C w z)=
          z+fill p h d (VisitImpulseLayerFactor.seq level center (fun i a b=>f i a b) l J-pack p h d z)
        rw [ih,hPack]
        have hCz : C w z=z+fill p h d (J-pack p h d z) := hC w z
        rw [hCz]
        change _ = z+fill p h d (VisitImpulseLayerFactor.seq level center (fun i a b=>f i a b) l J-pack p h d z)
        simp only [map_sub]
        abel
  refine ⟨steps,hValid,?_,defect_raw level C j hKeep nodes hN hLevel⟩
  funext z
  have hTree := eq_tree level center f h nodes hN hLevel
    (fun w=>⟨fun _=>w.property.1,fun _=>hAll w⟩) (pack p h d z)
  exact (hRun nodes z).trans (congrArg (fun x=>z+fill p h d (x-pack p h d z)) hTree)

end
end ColdStartV13.VisitImpulseTreeRNPlan
#print axioms ColdStartV13.VisitImpulseTreeRNPlan.actual

