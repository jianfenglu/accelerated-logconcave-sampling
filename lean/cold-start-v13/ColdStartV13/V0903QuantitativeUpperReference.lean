import ColdStartV13.VisitTerminalBPPaddedMomentum
import ColdStartV13.VisitTerminalNativeUpperPhysical
import ColdStartV13.V0903QuantitativePaddedLaw
import ColdStartV13.V0903SpareKLReduction
import ColdStartV13.VisitTerminalActualPrecisionPrice
import ColdStartV13.StandardAxiomAudit

/-! Factoring the actual physical reference and adding the one unused
fresh Gaussian do not change the lifted KL. No product representation
is assumed for the actual, generally dependent, momentum slots. -/
namespace ColdStartV13.V0903QuantitativeUpperReference
open MeasureTheory ProbabilityTheory InformationTheory Real WithLp TauCetiPort
open VisitTerminalComplementLift (vec)
open VisitTerminalBPPaddedMomentum (New Old cross_gaussian_product_toL2)
open VisitTerminalBetaFullNativeB0Law (X B S)
open VisitTerminalActualUpperLaw (pack equiv)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalSpareRotation (r)
open scoped ENNReal
noncomputable section
variable {m d : ℕ}

def split : B m d ≃ₗᵢ[ℝ]WithLp 2 (vec (Fin m×Fin d)×X d) where
  toLinearEquiv :=
    { toFun := fun z=>toLp 2 (toLp 2 (fun ij : Fin m×Fin d=>z (ij.1.castSucc,ij.2)),
          toLp 2 (fun j : Fin d=>z (Fin.last m,j)))
      invFun := fun z=>toLp 2 (fun ij : Fin (m+1)×Fin d=>
        Fin.lastCases (z.ofLp.2 ij.2) (fun j=>z.ofLp.1 (j,ij.2)) ij.1)
      left_inv := by
        intro z;apply PiLp.ext;intro ⟨i,j⟩
        induction i using Fin.lastCases <;> simp
      right_inv := by
        intro z
        apply WithLp.ofLp_injective
        apply Prod.ext
        · apply PiLp.ext;intro ij;simp
        · apply PiLp.ext;intro j;simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  norm_map' := by
    intro z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type,Fin.sum_univ_castSucc]
    rfl

def body (y : vec (Fin m×Fin d)) (j : Fin m) : X d := toLp 2 (fun t=>y (j,t))

theorem measurable_body : Measurable (body (m:=m) (d:=d)) := by
    apply Measurable.of_eval;intro j
    exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (fun t=>
      (measurable_pi_apply (j,t)).comp (WithLp.measurable_ofLp 2 _)))

theorem packed (prior : Measure (X d)) [IsProbabilityMeasure prior] :
    let Γ := prior.prod (stdGaussian (B m d))
    let ν := prior.prod ((stdGaussian (vec (Fin m×Fin d))).map body)
    Γ.map pack=ν.prod (stdGaussian (X d)) := by
  intro Γ ν
  let A:=vec (Fin m×Fin d)
  let γ:=stdGaussian (X d)
  let K:=fun z:B m d=>(split z).ofLp
  have mK : Measurable K := (WithLp.measurable_ofLp 2 _).comp split.continuous.measurable
  have eK : (stdGaussian (B m d)).map K=(stdGaussian A).prod γ := by
    rw [show K=ofLp ∘ (split (m:=m) (d:=d)) from rfl,
      ←Measure.map_map (WithLp.measurable_ofLp 2 _) split.continuous.measurable,stdGaussian_map,
      ←cross_gaussian_product_toL2 (U:=A) (V:=X d),Measure.map_map
        (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    exact Measure.map_id
  have mb := measurable_body (m:=m) (d:=d)
  let A₁:=MeasurableEquiv.prodAssoc (α:=X d) (β:=A) (γ:=X d)
  let F:=Prod.map (id : X d→X d) (body (d:=d) (m:=m))
  have mF : Measurable F := measurable_id.prodMap mb
  have h1 : Γ.map (Prod.map (id : X d→X d) K)=prior.prod ((stdGaussian A).prod γ) := by
    rw [←Measure.map_prod_map prior (stdGaussian (B m d)) measurable_id mK,Measure.map_id,eK]
  have h2 : (prior.prod ((stdGaussian A).prod γ)).map A₁.symm=(prior.prod (stdGaussian A)).prod γ :=
    (measurePreserving_prodAssoc prior (stdGaussian A) γ).symm.map_eq
  have h3 : (prior.prod (stdGaussian A)).map F=ν := by
    rw [←Measure.map_prod_map prior (stdGaussian A) measurable_id mb,Measure.map_id]
  have h4 : (((prior.prod (stdGaussian A)).prod γ).map (Prod.map F (id : X d→X d)))=ν.prod γ := by
    rw [←Measure.map_prod_map _ _ mF measurable_id,Measure.map_id,h3]
  rw [←h4,←h2,←h1,Measure.map_map A₁.symm.measurable (measurable_id.prodMap mK),
    Measure.map_map (mF.prodMap measurable_id) (A₁.symm.measurable.comp (measurable_id.prodMap mK))]
  rfl

/-- KL is unchanged in every full padded orthogonal chart. Its value
is the entropy of the true (unrotated) native upper density. -/
theorem padded (U : Old m d≃ₗᵢ[ℝ]New m d) (prior : Measure (X d)) [IsProbabilityMeasure prior]
    (Γ : Measure (S m d)) [IsProbabilityMeasure Γ] :
    let E:=V0903QuantitativePaddedLaw.push U
    let γ:=stdGaussian (X d)
    klDiv ((Γ.prod γ).map E) (prior.prod (stdGaussian (New m d)))=
      klDiv Γ (prior.prod (stdGaussian (B m d))) := by
  intro E γ
  let Q:=prior.prod (stdGaussian (B m d))
  let T:=(U:Old m d→New m d) ∘ toLp 2
  have mT : Measurable T := U.continuous.measurable.comp (WithLp.measurable_toLp 2 _)
  have hT : ((stdGaussian (B m d)).prod γ).map T=stdGaussian (New m d) := by
    rw [←Measure.map_map U.continuous.measurable (WithLp.measurable_toLp 2 _),cross_gaussian_product_toL2,
      stdGaussian_map]
  have hQ : (Q.prod γ).map E=prior.prod (stdGaussian (New m d)) := by
    rw [show (E:_→_)=Prod.map (id:X d→X d) T ∘ MeasurableEquiv.prodAssoc from rfl,
      ←Measure.map_map (measurable_id.prodMap mT) MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc prior (stdGaussian (B m d)) γ).map_eq,
      ←Measure.map_prod_map _ _ measurable_id mT,Measure.map_id,hT]
  let h:=klDiv_map_le (Γ.prod γ) (Q.prod γ) E.continuous.measurable
  let k:=klDiv_map_le ((Γ.prod γ).map E) ((Q.prod γ).map E) E.symm.continuous.measurable
  rw [Measure.map_map E.symm.continuous.measurable E.continuous.measurable,
    Measure.map_map E.symm.continuous.measurable E.continuous.measurable,
    show (⇑E.symm ∘ ⇑E)=id from funext E.symm_apply_apply,Measure.map_id,Measure.map_id] at k
  rw [←hQ,h.antisymm k,←Measure.compProd_const,←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
  simp [Q]

/-- The full entropy in the first KL projection is precisely the
same real entropy differentiated by V0903LiftedPrecision.actual.
Only the actual one-spare equality of laws appears as input (supplied
by BPActualUpperDensity); no entropy equality is assumed. -/
theorem full (U : Old m d≃ₗᵢ[ℝ]New m d) (prior : Measure (X d)) [IsProbabilityMeasure prior]
    (μ Γ : Measure (S m d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure Γ]
    (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p:ℝ} (hp : 10≤p) :
    let δ:=(rho η)⁻¹
    let s:=fun z:S m d=>(pack z).1
    let x:=VisitNativeTraceRead.peek (Fin.last m) (d:=d)
    let γ:=stdGaussian (X d)
    let ν:=prior.prod ((stdGaussian (vec (Fin m×Fin d))).map body)
    let H:=VisitTerminalCalibratedDirect.hi (fun z:S m d=>z.1)
      (fun z j=>VisitNativeTraceRead.peek j.castSucc z) x η p
    Γ.map pack=(μ.prod γ).map H →
    klDiv ((Γ.prod γ).map (V0903QuantitativePaddedLaw.push U)) (prior.prod (stdGaussian (New m d)))=
      klDiv (V0903SpareKLReduction.upper μ s x p δ) (ν.prod (γ.prod γ)) := by
  intro δ s x γ ν H hΓ
  let Q:=prior.prod (stdGaussian (B m d))
  have mE:= (equiv d m).continuous.measurable
  have mE':= (equiv d m).symm.continuous.measurable
  have ms : Measurable s := measurable_fst.comp mE
  have mx : Measurable x := (VisitNativeTraceRead.peek (Fin.last m) (d:=d)).continuous.measurable
  have hd : 0<δ := inv_pos.2 (VisitTerminalPaddedFrame.rho_price η hm).1
  have hδ : δ^2<p := by
    have hk : δ^2≤128/127 := (VisitTerminalPaddedFrame.dirs η i hm).2.2.2.2.2.2.2
    linarith
  let E:=equiv d m
  have ec : klDiv Γ Q=klDiv (Γ.map E) (Q.map E) := by
    apply le_antisymm _ (klDiv_map_le Γ Q mE)
    have h:=klDiv_map_le (Γ.map E) (Q.map E) mE'
    rw [Measure.map_map mE' mE,Measure.map_map mE' mE,
      show (⇑E.symm ∘ ⇑E)=id from funext E.symm_apply_apply,Measure.map_id,Measure.map_id] at h
    exact h
  have ha := VisitTerminalPaddedSpareBound.amplitude η i hm hp
  have law : (μ.prod γ).map H=V0903SampledOU.draw μ s x (r p δ) := by
    unfold V0903SampledOU.draw
    congr 1
    funext z
    dsimp only [H,VisitTerminalCalibratedDirect.hi,V0903OUFibre.observe]
    rw [ha.1]
    rfl
  let : IsProbabilityMeasure ((stdGaussian (vec (Fin m×Fin d))).map body) :=
    (Measure.isProbabilityMeasure_map_iff measurable_body.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure _ _
  have ihγ := packed (m:=m) prior
  rw [padded,ec,show (E:_→_)=pack from rfl,ihγ,hΓ,law,
    V0903SpareKLReduction.exact_kl μ ν s x ms mx hd hδ]

end
end ColdStartV13.V0903QuantitativeUpperReference
#assert_standard_axioms ColdStartV13.V0903QuantitativeUpperReference.packed
#assert_standard_axioms ColdStartV13.V0903QuantitativeUpperReference.padded

#assert_standard_axioms ColdStartV13.V0903QuantitativeUpperReference.full
