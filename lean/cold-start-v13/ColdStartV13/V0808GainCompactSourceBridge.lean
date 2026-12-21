import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainCompactHighScore
import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitReducedSpareLaw
import ColdStartV13.VisitSourceSpareScoreProjection
import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.WarmArrayLikelihood

/-! The original spare-degraded array at fixed deterministic length, old momentum
and precision has exactly the compact rank-one fill law. Both sides refer to the
same old momentum, not separate choices of a conditional distribution. -/
namespace ColdStartV13.V0808GainOriginalSpareDraw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
noncomputable section
variable {d grid h : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d

theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1))
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (P : X) :
    let η := physicalCoeffs ζ s
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let Q := lift (d:=d) (column ζ s p)
    ((stdGaussian A).prod (stdGaussian X)).map
      (attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) P) =
      ((stdGaussian X).prod (stdGaussian A)).map
        (fun z : X×A=>replaceProjection Q (gainRead β (Real.sqrt (1-β^2)) P z.1) z.2) := by
  intro η e β j a Q
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs ζ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg ζ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hR : 0<1-mass η := by linarith
  have he : e j=Real.sqrt (1-mass η) := @Fin.snoc_last _ (fun _=>ℝ) _ η
  have hpR : 0<e j := he ▸ Real.sqrt_pos.mpr hR
  have hRlo : 127/128≤(e j)^2 := by rw [he,Real.sq_sqrt hR.le];linarith
  let f : A×X→A := attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) P
  let g := gainRead β (Real.sqrt (1-β^2)) P
  let J := fun z : X×A=>z.2+Q z.1
  have hf : Measurable f := by unfold f attenuateSample replaceProjection;fun_prop
  have hg' : Measurable g := by unfold g gainRead;fun_prop
  have hJ : Measurable J := by unfold J;fun_prop
  have hread : Measurable (readAndComplement Q) := Q.adjoint.continuous.measurable.prodMk (remainder Q).continuous.measurable
  have hbase := VisitReducedSpareLaw.source_spare_law e j
    (spareCompletion_unit η (hη.trans (by norm_num))) hpR hRlo hp P
  change ((stdGaussian A).prod (stdGaussian X)).map (readAndComplement Q ∘ f)=
    ((stdGaussian X).map g).prod ((stdGaussian A).map (remainder Q)) at hbase
  have hcomp : J ∘ (readAndComplement Q ∘ f)=f := by
    funext z
    change remainder Q (f z)+Q (Q.adjoint (f z))=f z
    simp only [remainder,sub_apply,id_apply,comp_apply,sub_add_cancel]
  have hmp := Measure.map_prod_map (stdGaussian X) (stdGaussian A) hg' (remainder Q).continuous.measurable
  calc
    ((stdGaussian A).prod (stdGaussian X)).map f =
        ((((stdGaussian A).prod (stdGaussian X)).map (readAndComplement Q ∘ f)).map J) := by
      rw [Measure.map_map hJ (hread.comp hf),hcomp]
    _=(((stdGaussian X).map g).prod ((stdGaussian A).map (remainder Q))).map J := congrArg (fun μ : Measure (X×A)=>μ.map J) hbase
    _=((stdGaussian X).prod (stdGaussian A)).map (J ∘ Prod.map g (remainder Q)) := by
      rw [hmp,Measure.map_map hJ (hg'.prodMap (remainder Q).continuous.measurable)]
    _=_ := by
      congr 1
      funext z
      exact (replaceProjection_split Q (g z.1) z.2).symm

end
end ColdStartV13.V0808GainOriginalSpareDraw
#assert_standard_axioms ColdStartV13.V0808GainOriginalSpareDraw.actual
#print axioms ColdStartV13.V0808GainOriginalSpareDraw.actual



/-! The original compact observed law at all admissible precisions arises from
one common (X,P,A) tape. Varying precision moves only its independent last
spare noise. The actual E is applied only after this equality. -/
namespace ColdStartV13.V0808GainCompactSpareLaw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.V0808GainCompactHighScore.Draw (fill measurable_fill)
open scoped ENNReal
noncomputable section
variable {d grid h H : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : State d (n+1)≃State d (n+1)) (hE : Continuous E) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let e := spareCompletion η
    let β := precisionGain p
    let j := Fin.last n
    let a := spareGain e j β
    let draw := fun w : (X×X)×(A×X)=>(w.1.1,
      attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) w.1.2 w.2)
    observed Λ ζ s p hH E=(Λ.prod ((stdGaussian A).prod (stdGaussian X))).map (E ∘ draw) := by
  intro η e β j a D
  let σ := Real.sqrt (1-β^2)
  let Q := lift (d:=d) (column (hH ▸ ζ : Reduction grid (h+1)) s p)
  let Γ := stdGaussian X
  let G := stdGaussian A
  have hD : Measurable D := by unfold D attenuateSample replaceProjection;fun_prop
  have hT := measurable_take (grid:=grid) (d:=d) hH
  have hObs : observed Λ ζ s p hH E=(observed Λ ζ s p hH (id : State d (n+1)→State d (n+1))).map E := by
    change (wide Λ ζ s p).map ((E : _→_) ∘ take hH)=((wide Λ ζ s p).map (take hH)).map E
    exact (Measure.map_map hE.measurable hT).symm
  rw [hObs,V0808GainCompactHighScore.Draw.actual Λ hg ζ hH hs hp,
    Measure.map_map hE.measurable (measurable_fill Q)]
  apply Measure.ext_of_lintegral
  intro f hf
  let g : X×X→A→ℝ≥0∞ := fun r y=>f (E (fill Q (r,y)))
  have hgf : Measurable (Function.uncurry g) := hf.comp (hE.measurable.comp (measurable_fill Q))
  let W := observeMomentum (E:=X) β σ
  have hW : Measurable W := by unfold W observeMomentum;fun_prop
  let V := fun r : X×X=>∫⁻ y,g r y ∂G
  have h1 : Measurable V := hgf.lintegral_prod_right'
  rw [lintegral_map hf (hE.measurable.comp (measurable_fill Q)),
    lintegral_map hf (hE.measurable.comp hD)]
  change (∫⁻ z,Function.uncurry g z ∂((Λ.prod Γ).map W).prod G)=
    ∫⁻ z,f (E (D z)) ∂Λ.prod (G.prod Γ)
  calc
    _ = ∫⁻ x,V x ∂(Λ.prod Γ).map W := lintegral_prod (Function.uncurry g) hgf.aemeasurable
    _ = ∫⁻ z,(V ∘ W) z ∂Λ.prod Γ := lintegral_map h1 hW
    _ = ∫⁻ r,∫⁻ u,V (W (r,u)) ∂Γ ∂Λ := lintegral_prod (V ∘ W) (h1.comp hW).aemeasurable
    _ = ∫⁻ r,∫⁻ z,f (E (D (r,z))) ∂G.prod Γ ∂Λ := by
      apply lintegral_congr
      intro r
      let Atest := fun y : A=>f (E (r.1,y))
      let rdraw := attenuateSample (lift (d:=d) e) (lift (basis j)) a (Real.sqrt (1-a^2)) r.2
      let rfill := fun z : X×A=>replaceProjection Q (gainRead β σ r.2 z.1) z.2
      have hm : Measurable Atest := hf.comp (hE.measurable.comp (measurable_const.prodMk measurable_id))
      have hrd : Measurable rdraw := by unfold rdraw attenuateSample replaceProjection;fun_prop
      have hrf : Measurable rfill := by unfold rfill gainRead replaceProjection;fun_prop
      have hlaw := V0808GainOriginalSpareDraw.actual hg (hH ▸ ζ : Reduction grid (h+1)) hs hp r.2
      change (G.prod Γ).map rdraw=(Γ.prod G).map rfill at hlaw
      change (∫⁻ u,∫⁻ y,Atest (rfill (u,y)) ∂G ∂Γ)=∫⁻ z,Atest (rdraw z) ∂G.prod Γ
      calc
        _ = ∫⁻ z,(Atest ∘ rfill) z ∂Γ.prod G := (lintegral_prod (Atest ∘ rfill) (hm.comp hrf).aemeasurable).symm
        _ = ∫⁻ y,Atest y ∂(Γ.prod G).map rfill := (lintegral_map hm hrf).symm
        _ = ∫⁻ y,Atest y ∂(G.prod Γ).map rdraw := congrArg (fun μ : Measure A=>∫⁻ y,Atest y ∂μ) hlaw.symm
        _ = _ := lintegral_map hm hrd
    _ = _ := (lintegral_prod (f ∘ E ∘ D) (hf.comp (hE.measurable.comp hD)).aemeasurable).symm


end
end ColdStartV13.V0808GainCompactSpareLaw
#assert_standard_axioms ColdStartV13.V0808GainCompactSpareLaw.actual
#print axioms ColdStartV13.V0808GainCompactSpareLaw.actual



/-! At each original fixed length the full raw compact-array likelihood is
the true old normalized OU likelihood evaluated on its own retained read. -/
namespace ColdStartV13.V0808GainCompactLikelihood
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : Measurable k)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let Q := lift (d:=d) (column (hH ▸ ζ : Reduction grid (h+1)) s p)
    observed Λ ζ s p hH (id : S→S)=densityLaw ((stdGaussian X).prod (stdGaussian A))
      (fun z=>k (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
  intro Q
  let μ := momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))
  let γ := stdGaussian X
  let T : X×X→Joint X := WithLp.toLp 2
  let w := fun z : Joint X=>ENNReal.ofReal (k z)
  have hw : Measurable w := hk.ennreal_ofReal
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hD : μ=((γ.prod γ).withDensity (w ∘ T)) :=
    VisitActualPhaseMomentumL2.actual_observed_relative_density Λ (precisionGain p) k hk hLaw
  rw [V0808GainCompactHighScore.Draw.actual Λ hg ζ hH hs hp]
  change (μ.prod (stdGaussian A)).map (V0808GainCompactHighScore.Draw.fill Q)=_
  rw [hD]
  exact WarmArrayLikelihood.actual_array_likelihood γ Q
    (V0808GainCompactHighScore.Iso.actual hg (hH ▸ ζ : Reduction grid (h+1)) hs hp) (hw.comp hT)

end
end ColdStartV13.V0808GainCompactLikelihood
#assert_standard_axioms ColdStartV13.V0808GainCompactLikelihood.actual
#print axioms ColdStartV13.V0808GainCompactLikelihood.actual



/-! A single original compact latent kernel for every precision in the
same selected chart. No conditional coupling is postulated. -/
namespace ColdStartV13.V0808GainCompactDisintegration
open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
noncomputable section
set_option maxHeartbeats 1500000

def erase {d n : ℕ} (j : Fin n) (x : State d n) := x-atom j (peek j x)
def nonspare {n : ℕ} (η : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.snoc η 0
theorem read_atom {d n : ℕ} (a : Fin n→ℝ) (j : Fin n) (v : Space d) :
    (lift a).adjoint ((atom j v).2)=a j • v := by
  ext i
  simp only [adjoint_apply_coord]
  have hh (k : Fin n) : (atom j v).2 (k,i)=basis j k*v i := lift_apply _ _ _
  simp only [hh,basis,ite_mul,one_mul,zero_mul, mul_ite,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl
theorem read_split {d n : ℕ} (η : Fin n→ℝ) (A : ArraySpace (n+1) d) :
    let ρ := Real.sqrt (1-∑ i,(η i)^2)
    (lift (spareCompletion η)).adjoint A =
      (lift (nonspare η)).adjoint A+ρ • readBlock (Fin.last n) A := by
  intro ρ
  ext j
  change ((lift (spareCompletion η)).adjoint A).ofLp j =
    ((lift (nonspare η)).adjoint A).ofLp j + ρ * (readBlock (Fin.last n) A).ofLp j
  rw [adjoint_apply_coord,adjoint_apply_coord]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [spareCompletion,nonspare,Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
  rfl
theorem native_gain {n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)=
      Real.sqrt (spareVariance (∑i,(η i)^2) p)/Real.sqrt (1-∑ i,(η i)^2) := by
  rw [VisitReducedArrayGainGeometry.reduced_enlarged_spare_gain_exact η hη]
  have hp0 : 0≤p/(1+p) := by positivity
  unfold precisionGain spareVariance
  rw [Real.sq_sqrt hp0]
theorem native_spare {d n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (P : Space d) (A : ArraySpace (n+1) d) (G : Space d) :
    let c := ∑ i,(η i)^2
    let Y := replaceProjection (lift (spareCompletion η)) P A
    let R := (lift (nonspare η)).adjoint Y
    let a := spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let S := attenuateSample (lift (spareCompletion η)) (lift (basis (Fin.last n))) a (Real.sqrt (1-a^2)) P (A,G)
    (∀ i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) ∧
    readBlock (Fin.last n) S=(Real.sqrt (spareVariance c p)/(1-c)) • (P-R)+(Real.sqrt (1-a^2)) • G := by
  intro c Y R a S
  have hρ : 0<Real.sqrt (1-c) := Real.sqrt_pos.mpr (by change 0<1-∑ i,(η i)^2; linarith)
  have hJ : (lift (d:=d) (spareCompletion η)).adjoint.comp (lift (spareCompletion η))=ContinuousLinearMap.id ℝ (Space d) :=
    lift_isometry _ (spareCompletion_unit η (hη.trans (by norm_num)))
  have hR := read_replacement (lift (spareCompletion η)) hJ P A
  have hR' : Real.sqrt (1-c) • readBlock (Fin.last n) Y=P-R := by
    have H := read_split η Y
    dsimp only at H
    rw [show (lift (spareCompletion η)).adjoint Y=P from hR] at H
    rw [H]; dsimp [R,c]; abel
  have hg : a=Real.sqrt (spareVariance c p)/Real.sqrt (1-c) := native_gain η hη hp
  refine ⟨?_,?_⟩
  · intro i
    ext j
    change S (i.castSucc,j)=Y (i.castSucc,j)
    rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (i.castSucc,j)]
    exact ite_eq_right (Fin.castSucc_ne_last i)
  · have he : readBlock (Fin.last n) S = a • readBlock (Fin.last n) Y+(Real.sqrt (1-a^2)) • G := by
      ext j
      change S (Fin.last n,j)=a*Y (Fin.last n,j)+(Real.sqrt (1-a^2))*G j
      rw [attenuation_changes_only_spare (spareCompletion η) (Fin.last n) a _ P (A,G) (Fin.last n,j)]
      simp only [ite_true]
      rfl
    rw [he]
    have hcoeff : a=(Real.sqrt (spareVariance c p)/(1-c))*Real.sqrt (1-c) := by
      rw [hg]
      have hs : Real.sqrt (1-c) * Real.sqrt (1-c)=1-c := by
        rw [←pow_two,Real.sq_sqrt (Real.sqrt_pos.mp hρ).le]
      field_simp [hρ.ne',show 1-c≠0 from (Real.sqrt_pos.mp hρ).ne']
      rw [pow_two,hs]
    rw [show a • readBlock (Fin.last n) Y=
      (Real.sqrt (spareVariance c p)/(1-c)) • (Real.sqrt (1-c) • readBlock (Fin.last n) Y) from by rw [smul_smul,←hcoeff]]
    rw [hR']
def split {d n : ℕ} (j : Fin n) (x : State d n) : State d n×Space d := (erase j x,peek j x)

theorem erase_cont {d n : ℕ} (j : Fin n) : Continuous (erase (d:=d) j) := by
  unfold erase
  fun_prop

theorem split_cont {d n : ℕ} (j : Fin n) : Continuous (split (d:=d) j) :=
  (erase_cont j).prodMk (peek j).continuous

theorem split_C {d n : ℕ} (C : State d n≃State d n) (j : Fin n)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x u,C (x+atom j u)=C x+atom j u) (x : State d n) :
    split j (C x)=(C (erase j x),peek j x) := by
  have h := ht x (-peek j x)
  rw [map_neg,←sub_eq_add_neg,←sub_eq_add_neg] at h
  exact Prod.ext (by unfold split erase; rw [hs,h]) (hs x)

theorem erase_last_eq {d n : ℕ} (X : Space d) (Y S : ArraySpace (n+1) d)
    (h : ∀i : Fin n,readBlock i.castSucc S=readBlock i.castSucc Y) :
    erase (Fin.last n) (X,S)=erase (Fin.last n) (X,Y) := by
  apply Prod.ext (by rfl)
  ext ij
  obtain ⟨i,j⟩ := ij
  change S (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) S) j =
    Y (i,j)-basis (Fin.last n) i * (readBlock (Fin.last n) Y) j
  induction i using Fin.lastCases with
  | last => simp [basis,readBlock_apply]
  | cast i =>
      have hi := congrArg (fun w : Space d=>w j) (h i)
      simp only [basis,Fin.castSucc_ne_last,↓reduceIte,zero_mul,sub_zero]
      exact hi

def contraction {d n : ℕ} (η : Fin n→ℝ) : State d (n+1)→L[ℝ]Space d :=
  (lift (nonspare η)).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)

theorem contraction_erase {d n : ℕ} (η : Fin n→ℝ) (x : State d (n+1)) :
    contraction η (erase (Fin.last n) x)=contraction η x := by
  have hz (u : Space d) : contraction η (atom (Fin.last n) u)=0 := by
    change (lift (nonspare η)).adjoint (atom (Fin.last n) u).2=0
    rw [read_atom]
    simp [nonspare]
  rw [erase,map_sub,hz,sub_zero]

def latentMap {R : Type*} {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (z : (Space d×Space d)×R) : State d (n+1)×Space d :=
  let Y := replaceProjection (lift (spareCompletion η)) z.1.1 (B z.2)
  (C (erase (Fin.last n) (z.1.2,Y)),z.1.1)

theorem latent_measurable {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) :
    Measurable (latentMap B η C) := by
  let Y := fun z : (Space d×Space d)×ArraySpace (n+1) d =>
    (C (erase (Fin.last n) (z.1.2,replaceProjection (lift (spareCompletion η)) z.1.1 z.2)),z.1.1)
  have hY : Continuous Y := by
    unfold Y replaceProjection
    exact (hC.comp ((erase_cont _).comp (by fun_prop))).prodMk (by fun_prop)
  exact hY.measurable.comp (measurable_id.prodMap hB)

def lawSource {R : Type*} [MeasurableSpace R] {d n : ℕ} (B : R→ArraySpace (n+1) d) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (ρ : Measure (Space d×Space d)) (τ : Measure R) :
    Measure (State d (n+1)×Space d) :=
  (ρ.prod τ).map (latentMap B η C)

theorem lawSource_prob {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    IsProbabilityMeasure (lawSource B η C ρ τ) := 
  (Measure.isProbabilityMeasure_map_iff (latent_measurable B hB η C hC).aemeasurable).2 inferInstance

theorem joint {R : Type*} [MeasurableSpace R] {d n : ℕ}
    (B : R→ArraySpace (n+1) d) (hB : Measurable B) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ρ : Measure (Space d×Space d)) [IsProbabilityMeasure ρ] (τ : Measure R) [IsProbabilityMeasure τ] :
    let M := lawSource B η C ρ τ
    letI := lawSource_prob B hB η C hC ρ τ
    ∀ {p : ℝ}, 10≤p →
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let a := spareGain (spareCompletion η) j (precisionGain p)
    let raw := (ρ.prod (τ.prod (stdGaussian (Space d)))).map
      (fun z : (Space d×Space d)×(R×Space d) =>
        (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
          z.1.1 (B z.2.1,z.2.2)))
    (raw.map C).map (split j) =
      M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) (contraction η ∘ C.symm) p := by
  intro M p hp c j a raw
  let Γ := stdGaussian (Space d)
  let S := fun z : (Space d×Space d)×(R×Space d) =>
    (z.1.2,attenuateSample (lift (spareCompletion η)) (lift (basis j)) a (Real.sqrt (1-a^2))
      z.1.1 (B z.2.1,z.2.2))
  let m := (contraction η ∘ C.symm)
  let A : ((Space d×Space d)×R)×Space d ≃ᵐ (Space d×Space d)×(R×Space d) := MeasurableEquiv.prodAssoc
  let G := fun z : (State d (n+1)×Space d)×Space d=>
    (z.1.1,sourceSpareRow c p (m z.1.1) (z.1.2,z.2))
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hL := latent_measurable B hB η C hC
  let : IsProbabilityMeasure M := lawSource_prob B hB η C hC ρ τ
  have hG : Measurable G := by
    unfold G sourceSpareRow
    exact (measurable_fst.comp measurable_fst).prodMk (by fun_prop)
  have hS : Measurable S := by
    unfold S attenuateSample replaceProjection
    fun_prop
  change (((ρ.prod (τ.prod Γ)).map S).map C).map (split j) =
    M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>c) m p
  rw [Measure.map_map (split_cont j).measurable hC.measurable,
    Measure.map_map ((split_cont j).measurable.comp hC.measurable) hS,
    ←(measurePreserving_prodAssoc ρ τ Γ).map_eq,
    Measure.map_map (((split_cont j).measurable.comp hC.measurable).comp hS) A.measurable]
  calc
    _ = ((ρ.prod τ).prod Γ).map (G ∘ (Prod.map (latentMap B η C) id)) := by
      congr 1
      funext z
      have h := native_spare η hη hp z.1.1.1 (B z.1.2) z.2
      rcases h with ⟨hE,hP⟩
      change split j (C (S (A z)))=G (Prod.map (latentMap B η C) id z)
      rw [split_C C j hs ht]
      let Y := replaceProjection (lift (spareCompletion η)) z.1.1.1 (B z.1.2)
      change (C (erase j (S (A z))),peek j (S (A z))) =
        (C (erase j (z.1.1.2,Y)),sourceSpareRow c p (contraction η (C.symm (C (erase j (z.1.1.2,Y))))) (z.1.1.1,z.2))
      rw [Equiv.symm_apply_apply,contraction_erase]
      apply Prod.ext
      · exact congrArg C (erase_last_eq z.1.1.2 _ _ hE)
      · change _ = sourceSpareRow c p (contraction η (z.1.1.2,Y)) (z.1.1.1,z.2)
        have hgain : retainedGain c p = a := (native_gain η hη hp).symm
        unfold sourceSpareRow
        rw [hgain]
        exact hP
    _ = (M.prod Γ).map G := by
      rw [←Measure.map_map hG (hL.prodMap measurable_id),
        ←Measure.map_prod_map _ _ hL measurable_id,Measure.map_id]
      rfl
    _ = _ := by
      conv_lhs => rw [←M.disintegrate M.condKernel]
      exact sourceSpareJoint_eq M.fst M.condKernel measurable_const hm p

variable {d grid h H : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    ∀ p,10≤p → (observed Λ ζ s p hH E).map (split (Fin.last n)) =
      M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>∑i,(η i)^2) m p := by
  intro η m ρ M p hp
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hj := joint id measurable_id η hη E hE hI hsp ht ρ (stdGaussian A) hp
  let e := spareCompletion η
  let j := Fin.last n
  let a := spareGain e j (precisionGain p)
  let D := fun z : (X×X)×(A×X)=>(z.1.2,attenuateSample (lift e) (lift (basis j)) a (Real.sqrt (1-a^2)) z.1.1 z.2)
  let S₀ : (X×X)×(A×X)→(X×X)×(A×X) := Prod.map Prod.swap id
  let γ := (stdGaussian A).prod (stdGaussian X)
  have hD : Measurable D := by unfold D attenuateSample replaceProjection;fun_prop
  have hS : Measurable S₀ := measurable_swap.prodMap measurable_id
  have hμ : (Λ.prod γ).map S₀=ρ.prod γ := by
    simpa [S₀,ρ] using (Measure.map_prod_map Λ γ measurable_swap measurable_id).symm
  change (((ρ.prod γ).map D).map E).map (split j)=_ at hj
  rw [V0808GainCompactSpareLaw.actual Λ hg ζ hH hs hp E hE]
  rw [←hμ,Measure.map_map hD hS,Measure.map_map hE.measurable (hD.comp hS)] at hj
  exact hj

end
end ColdStartV13.V0808GainCompactDisintegration
#assert_standard_axioms ColdStartV13.V0808GainCompactDisintegration.actual
#print axioms ColdStartV13.V0808GainCompactDisintegration.actual



/-! Same original retained-source kernel at every precision, expressed in both
densities needed for uniqueness of the canonical score. The actual high
mark is square integrable on that very source without assuming a high moment. -/
namespace ColdStartV13.V0808GainCompactSourceHigh
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.V0808GainCompactDisintegration (contraction split split_cont erase lawSource lawSource_prob)
open scoped ENNReal
noncomputable section
variable {d grid h H : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    let J := M.fst ⊗ₘ sourceSpareKernel M.condKernel (fun _=>∑i,(η i)^2) m p
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    let j := Fin.last n
    let fill := fun z : S×X=>z.1+atom j z.2
    let Γ := (stdGaussian X).prod (stdGaussian A)
    (((densityLaw Γ (fun z=>k (WithLp.toLp 2 (z.1,(lift b).adjoint z.2)))).map E).map
      (split j)=J) ∧ MemLp ((observedMark k p b E) ∘ fill) 2 J := by
  intro η m ρ M J b j fill Γ
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  have hJ : (observed Λ ζ s p hH E).map (split j)=J :=
    V0808GainCompactDisintegration.actual Λ hg ζ hH hs E hE hI hsp ht p hp
  have hObs : (observed Λ ζ s p hH (id : S→S)).map E=observed Λ ζ s p hH E := by
    change ((wide Λ ζ s p).map (take (d:=d) (grid:=grid) hH)).map (⇑E)=
      (wide Λ ζ s p).map ((⇑E : S→S) ∘ take (grid:=grid) (d:=d) hH)
    exact Measure.map_map hE.measurable (measurable_take (d:=d) (grid:=grid) hH)
  constructor
  · rw [←V0808GainCompactLikelihood.actual Λ hg ζ hH hs hp k hk.continuous.measurable hLaw,
      hObs,hJ]
  · have hX := V0808GainCompactHighScore.high_L2 Λ ν hKL hg ζ hH hs hp E hE hI k hk hkP hLaw
    have hm : Measurable (observedMark k p b E ∘ fill) :=
      (VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b E hI k hk hkP).measurable.comp
        (measurable_fst.add ((atom j).continuous.measurable.comp measurable_snd))
    have hh : (observedMark k p b E ∘ fill) ∘ split j = observedMark k p b E := by
      funext y
      change observedMark k p b E (y-atom j (peek j y)+atom j (peek j y))=_
      rw [sub_add_cancel]
    rw [←hJ]
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (split_cont j).measurable.aemeasurable).2
      (hh.symm ▸ hX)

end
end ColdStartV13.V0808GainCompactSourceHigh
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceHigh.actual
#print axioms ColdStartV13.V0808GainCompactSourceHigh.actual

namespace ColdStartV13.V0808GainCompactSourceBridge
alias fixed_draw := ColdStartV13.V0808GainOriginalSpareDraw.actual
alias common_spare := ColdStartV13.V0808GainCompactSpareLaw.actual
alias raw_density := ColdStartV13.V0808GainCompactLikelihood.actual
alias latent := ColdStartV13.V0808GainCompactDisintegration.actual
alias actual := ColdStartV13.V0808GainCompactSourceHigh.actual
end ColdStartV13.V0808GainCompactSourceBridge
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceBridge.fixed_draw
#print axioms ColdStartV13.V0808GainCompactSourceBridge.fixed_draw
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceBridge.common_spare
#print axioms ColdStartV13.V0808GainCompactSourceBridge.common_spare
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceBridge.raw_density
#print axioms ColdStartV13.V0808GainCompactSourceBridge.raw_density
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceBridge.latent
#print axioms ColdStartV13.V0808GainCompactSourceBridge.latent
#assert_standard_axioms ColdStartV13.V0808GainCompactSourceBridge.actual
#print axioms ColdStartV13.V0808GainCompactSourceBridge.actual
