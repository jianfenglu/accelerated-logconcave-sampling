import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitReducedPaddedRows
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitCoefficientSourceBochner
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.WarmArrayLikelihood

/-! Exact original root pair finite-p keep. The irrelevant beta=1
source entropy and full chronological branches are excluded. -/
namespace ColdStartV13.V0808InitialRootReadKeep
open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.RetainedWarmLikelihood
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open scoped ENNReal
noncomputable section

variable {n m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace n d

theorem keep_std (i : Fin n ↪ Fin m) :
    (stdGaussian Y).map (keep i)=stdGaussian Z := by
  let K := keep (d:=d) i
  have hK : K.adjoint.adjoint.comp K.adjoint=ContinuousLinearMap.id ℝ Z := by
    simpa only [adjoint_adjoint] using (keep_coisometry (d:=d) i)
  simpa only [K,adjoint_adjoint] using projection_stdGaussian K.adjoint hK

/-- The precise observed read only sees the supported retained
coefficient. The spare is not lost if it is one of the selected rows. -/
theorem read_keep (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) :
    (lift (d:=d) e).adjoint=(lift (e ∘ i)).adjoint.comp (keep i) := by
  ext y k
  simp only [comp_apply,adjoint_apply_coord,Function.comp_apply,keep_apply]
  calc
    _ = ∑ j ∈ Finset.univ.map i,e j*y (j,k) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [h0 j hj,zero_mul])
    _ = _ := Finset.sum_map _ _ _

theorem square_mass (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) :
    (∑ j : Fin n,(e (i j))^2)=∑ j : Fin m,(e j)^2 := by
  calc
    _ = ∑ j ∈ Finset.univ.map i,(e j)^2 := (Finset.sum_map _ _ _).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [h0 j hj];norm_num)

theorem replace_keep (i : Fin n ↪ Fin m) (e : Fin m→ℝ)
    (h0 : ∀ j,j∉Finset.univ.map i→e j=0) (p : X) (y : Y) :
    keep i (replaceProjection (lift e) p y)=
      replaceProjection (lift (e ∘ i)) p (keep i y) := by
  unfold replaceProjection
  rw [map_add,read_keep i e h0]
  change keep i y+((keep i).comp (lift e)) (p-(lift (e ∘ i)).adjoint (keep i y))=_
  rw [keep_lift]
  rfl

/-- The finite precision projected score source has exactly the same
native conditional law after Gaussian restriction, including the
spare when selected. The source prior μ is arbitrary. -/
theorem finite_keep (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin n ↪ Fin m) (e : Fin m→ℝ) (h0 : ∀ j,j∉Finset.univ.map i→e j=0)
    {β : ℝ} (hb : 0<β) (hβ : β^2<1) (he : ∑ j,(e j)^2=β^2) :
    ((sourceRetainedJoint μ (axis β e) β).fst).map (keep i)=
      (sourceRetainedJoint μ (axis β (e ∘ i)) β).fst := by
  have he' : ∑ j,((e ∘ i) j)^2=β^2 := (square_mass i e h0).trans he
  let R := keep (d:=d) i
  let F := fun z : Z=>ENNReal.ofReal (Real.exp (ell μ β (normalizedRead β (e ∘ i) z)))
  have hF : Measurable F := ((Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).measurable.comp
    (normalizedRead β (e ∘ i)).continuous.measurable).ennreal_ofReal
  have hr (y : Y) : normalizedRead β e y=normalizedRead β (e ∘ i) (R y) := by
    change β⁻¹ • (lift e).adjoint y=β⁻¹ • (lift (e ∘ i)).adjoint (R y)
    rw [read_keep i e h0,comp_apply]
  have hh : (fun z : Y=>ENNReal.ofReal (Real.exp (ell μ β (normalizedRead β e z))))=F ∘ R := by
    funext z
    exact congrArg (fun x : X=>ENNReal.ofReal (Real.exp (ell μ β x))) (hr z)
  rw [law_density μ hb hβ e he,law_density μ hb hβ (e ∘ i) he',hh]
  change ((stdGaussian Y).withDensity (F ∘ R)).map R=(stdGaussian Z).withDensity F
  rw [map_weighted_pullback _ R.continuous.measurable hF,show (stdGaussian Y).map R=stdGaussian Z from keep_std i]

end
end ColdStartV13.V0808InitialRootReadKeep
namespace ColdStartV13.V0808InitialRootReadPair
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.V0808InitialRootReadKeep ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian
open scoped ENNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d

def rootSlot (m : ℕ) (hm : 0<m) : Fin m := ⟨0,hm⟩

def ends (m : ℕ) (hm : 0<m) : Fin 2 ↪ Fin (m+1) where
  toFun i := if i=0 then 0 else Fin.last m
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hv : 0=m := congrArg Fin.val h
      omega
    · exfalso
      have hv : m=0 := congrArg Fin.val h
      omega
    · rfl

@[simp] theorem ends_zero (hm : 0<m) : ends m hm 0=0 := rfl
@[simp] theorem ends_one (hm : 0<m) : ends m hm 1=Fin.last m := rfl

theorem support (hm : 0<m) (a : Fin m→ℝ) (h : ∀i,i≠rootSlot m hm→a i=0) (β : ℝ) :
    ∀i,i∉univ.map (ends m hm)→full β a i=0 := by
  intro i hi
  induction i using Fin.lastCases with
  | last =>
    exact (hi (mem_map.mpr ⟨1,mem_univ _,ends_one hm⟩)).elim
  | cast i =>
    simp only [full,Fin.lastCases_castSucc]
    apply h i
    intro he
    subst i
    exact hi (mem_map.mpr ⟨0,mem_univ _,(ends_zero hm).trans (Fin.ext rfl)⟩)

theorem ends_coeff (hm : 0<m) (a : Fin m→ℝ) (h : ∀i,i≠rootSlot m hm→a i=0)
    (β : ℝ) :
    full β a ∘ ends m hm =
      Fin.cases (a (rootSlot m hm)) (fun _ : Fin 1=>Real.sqrt (β^2-(a (rootSlot m hm))^2)) := by
  have hM : mass a=(a (rootSlot m hm))^2 := by
    unfold mass
    rw [Finset.sum_eq_single (rootSlot m hm)]
    · intro i _ hi
      rw [h i hi]
      norm_num
    · simp
  funext i
  fin_cases i
  · change full β a ((rootSlot m hm).castSucc)=a (rootSlot m hm)
    rw [full,Fin.lastCases_castSucc]
  · change full β a (Fin.last m)=Real.sqrt (β^2-(a (rootSlot m hm))^2)
    rw [full,Fin.lastCases_last,hM]

theorem read_compat (hm : 0<m) (a : Fin m→ℝ) (h : ∀i,i≠rootSlot m hm→a i=0)
    (β : ℝ) (y : ArraySpace (m+1) d) :
    (readBlock 0 y,normalizedRead β (full β a) y)=
      (readBlock 0 (keep (ends m hm) y),
        normalizedRead β (full β a ∘ ends m hm) (keep (ends m hm) y)) := by
  apply Prod.ext
  · ext j
    change y (0,j)=keep (ends m hm) y (0,j)
    rw [keep_apply,ends_zero]
  · change β⁻¹ • (lift (full β a)).adjoint y =
      β⁻¹ • (lift (full β a ∘ ends m hm)).adjoint (keep (ends m hm) y)
    rw [read_keep (ends m hm) (full β a) (support hm a h β),comp_apply]

theorem pair_law (μ : Measure X) [IsProbabilityMeasure μ] (hm : 0<m) (hn : 0<n)
    {β : ℝ} (hb : 0<β) (hβ : β^2<1)
    (a : Fin m→ℝ) (b : Fin n→ℝ) (ha : ∀j,j≠rootSlot m hm→a j=0) (hB : ∀j,j≠rootSlot n hn→b j=0)
    (he : a (rootSlot m hm)=b (rootSlot n hn)) (hMa : mass a≤β^2) (hMb : mass b≤β^2) :
    let μa := (sourceRetainedJoint μ (axis (d:=d) β (full β a)) β).fst
    let μb := (sourceRetainedJoint μ (axis (d:=d) β (full β b)) β).fst
    μa.map (fun y=>(readBlock 0 y,normalizedRead β (full β a) y)) =
      μb.map (fun y=>(readBlock 0 y,normalizedRead β (full β b) y)) := by
  intro μa μb
  let e := full β a ∘ ends m hm
  have hE : full β b ∘ ends n hn=e := by
    rw [ends_coeff hn b hB,show e=Fin.cases (a (rootSlot m hm)) (fun _ : Fin 1=>Real.sqrt (β^2-(a (rootSlot m hm))^2))
      from ends_coeff hm a ha β,he]
  let R : ArraySpace 2 d→X×X := fun y=>(readBlock 0 y,normalizedRead β e y)
  have hR : Measurable R :=
    (readBlock (d:=d) (0:Fin 2)).continuous.measurable.prodMk
      (normalizedRead β e).continuous.measurable
  have hRa : (fun y : ArraySpace (m+1) d=>(readBlock 0 y,normalizedRead β (full β a) y))=
      R ∘ keep (ends m hm) := funext (read_compat hm a ha β)
  have hRb : (fun y : ArraySpace (n+1) d=>(readBlock 0 y,normalizedRead β (full β b) y))=
      R ∘ keep (ends n hn) := by
    funext y
    exact (read_compat hn b hB β y).trans (by rw [hE]; rfl)
  rw [hRa,hRb,←Measure.map_map hR (keep (ends m hm)).continuous.measurable,
    ←Measure.map_map hR (keep (ends n hn)).continuous.measurable]
  change (((sourceRetainedJoint μ (axis β (full β a)) β).fst).map (keep (ends m hm))).map R =
    (((sourceRetainedJoint μ (axis β (full β b)) β).fst).map (keep (ends n hn))).map R
  rw [finite_keep μ (ends m hm) (full β a) (support hm a ha β) hb hβ (fixed_norm β a hMa),
    finite_keep μ (ends n hn) (full β b) (support hn b hB β) hb hβ (fixed_norm β b hMb),hE]

end
end ColdStartV13.V0808InitialRootReadPair

namespace ColdStartV13.V0808InitialRootReadLaw
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.V0808InitialRootReadPair
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRankOneGaussian
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem observed_full {n : ℕ} (η : Fin n→ℝ) (hη : mass η<1) {β : ℝ} (hb : 0<β) :
    (fun j=>β*observedColumn (spareCompletion η) (Fin.last n) β j)=full β η := by
  have hs : 0<Real.sqrt (1-mass η) := Real.sqrt_pos.mpr (sub_pos.mpr hη)
  funext j
  induction j using Fin.lastCases with
  | last =>
      simp only [observedColumn,full,Fin.lastCases_last,scaledSpare,ite_true,spareGain,
        spareCompletion,Fin.snoc_last]
      change β*((Real.sqrt (β^2-(1-(Real.sqrt (1-mass η))^2))/Real.sqrt (1-mass η))*
        Real.sqrt (1-mass η)/β)=Real.sqrt (β^2-mass η)
      rw [Real.sq_sqrt (sub_nonneg.mpr hη.le),sub_sub_cancel,
        div_mul_cancel₀ _ hs.ne',←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  | cast j =>
      simp only [observedColumn,full,Fin.lastCases_castSucc,scaledSpare,Fin.castSucc_ne_last,
        ite_false,spareCompletion,Fin.snoc_castSucc]
      rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']

def onlyRoot {n : ℕ} (i : Fin n) : ℝ := if i.val=0 then 1 else 0

def zeroLocal (p H : ℕ) : Reduction p H := fun _=>⟨0,by norm_num⟩

theorem table_off_root (p H : ℕ) (s : ℝ) (j : Fin (Total p H)) (hj : j≠0) :
    retained p H (zeroLocal p H) s j=0 := by
  refine Fin.cases (motive := fun j => j≠0 → retained p H (zeroLocal p H) s j=0) ?_ ?_ j hj
  · intro h
    exact (h rfl).elim
  · intro j _
    have hw (i : Fin (size p H)) : ClockScheduledRetainedColumn.reduced p H (zeroLocal p H) i=0 := by
      simp [ClockScheduledRetainedColumn.reduced,zeroLocal]
    let f : Fin (size p H+size p H)→ℝ := Fin.addCases
      (ClockScheduledRetainedColumn.reduced p H (zeroLocal p H)) (fun _ => (0:ℝ))
    have hf (k : Fin (size p H+size p H)) : f k=0 := by
      refine Fin.addCases (motive := fun i=>f i=0) ?_ ?_ k
      · intro i
        simp only [f,Fin.addCases_left,hw]
      · intro i
        simp only [f,Fin.addCases_right]
    change s*f j=0
    rw [hf,mul_zero]

theorem actual (μ : Measure X) [IsProbabilityMeasure μ]
    (grid H nw : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let a := VisitReducedArrayGainGeometry.reduced (paddedCoeff grid H nw g₁ g₂) onlyRoot
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let e := full β (retained grid H (zeroLocal grid H) s)
    let old := (sourceRetainedJoint μ (lift (d:=d) b) β).fst
    let table := (sourceRetainedJoint μ (axis (d:=d) β e) β).fst
    old.map (fun y=>(readBlock 0 y,(lift (d:=d) b).adjoint y)) =
      table.map (fun y=>(readBlock 0 y,normalizedRead β e y)) := by
  intro n β s a b e old table
  have hn : 0<n := by simp [n,paddedRows]
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hb,hlo,_⟩ := precisionGain_bounds hw
  have hβ : β^2<1 := by
    change (Real.sqrt (w/(1+w)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one₀ (by linarith)]
    linarith
  have h₀ (j : Fin n) : 0≤onlyRoot j∧onlyRoot j≤1 := by
    unfold onlyRoot
    split_ifs <;> norm_num
  have hMa : mass a≤1/128 :=
    (VisitReducedArrayGainGeometry.reduced_mass (paddedCoeff grid H nw g₁ g₂) onlyRoot
      (fun j=>(h₀ j).1) (fun j=>(h₀ j).2)).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
  have hSupp (j : Fin n) (hj : j≠0) : a j=0 := by
    have hj' : j.val≠0 := fun hh=>hj (Fin.ext hh)
    simp [a,VisitReducedArrayGainGeometry.reduced,onlyRoot,hj']
  have he₀ : a (0 : Fin n)=s := by
    have h : onlyRoot (0:Fin n)=1 := by simp [onlyRoot]
    change onlyRoot (0:Fin n)*paddedCoeff grid H nw g₁ g₂ 0=s
    rw [h,one_mul]
    exact paddedCoeff_initial grid H nw g₁ g₂
  have hAxis : axis (d:=d) β (full β a)=lift b := by
    unfold axis
    congr 1
    funext i
    rw [←congrFun (observed_full a (hMa.trans_lt (by norm_num)) hb) i,mul_div_cancel_left₀ _ hb.ne']
  have hMt : mass (retained grid H (zeroLocal grid H) s)≤β^2 := by
    obtain ⟨hs,hss⟩ := VisitGaussianDirection.sampleLength_small g₁ g₂
    have hn' : s^2*2≤1/128 := by
      change 0≤s at hs
      change s≤1/16 at hss
      nlinarith [mul_nonneg (sub_nonneg.mpr hss) (show 0≤1/16+s by positivity)]
    exact (retained_mass hg (zeroLocal grid H) s).trans (hn'.trans (by linarith))
  have hT : 0<Total grid H := by unfold Total; omega
  have ha₀ : V0808InitialRootReadPair.rootSlot n hn=0 :=
    Fin.ext (by simp [V0808InitialRootReadPair.rootSlot])
  have ht₀ : V0808InitialRootReadPair.rootSlot (Total grid H) hT=0 := Fin.ext rfl
  have h := pair_law (d:=d) μ hn hT hb hβ a (retained grid H (zeroLocal grid H) s)
    (fun j hj=>hSupp j (by simpa only [ha₀] using hj))
    (fun j hj=>table_off_root grid H s j (by simpa only [ht₀] using hj))
    (by rw [ha₀,ht₀,he₀];simp [retained,bare])
    (hMa.trans (by linarith)) hMt
  change ((sourceRetainedJoint μ (axis β (full β a)) β).fst).map
      (fun y=>(readBlock 0 y,normalizedRead β (full β a) y)) =
    table.map (fun y=>(readBlock 0 y,normalizedRead β e y)) at h
  rw [←axis_read β (full β a),hAxis] at h
  exact h

end
end ColdStartV13.V0808InitialRootReadLaw

#assert_standard_axioms ColdStartV13.V0808InitialRootReadLaw.actual
#print axioms ColdStartV13.V0808InitialRootReadLaw.actual

