import ColdStartV13.VisitImpulseKeepLaw
import ColdStartV13.VisitCoefficientPhysicalPath

/-! Both the padded original initial path and the gain-price table
have the same two genuine supported slots when local gain is zero.
The bridge preserves the joint root block and normalized momentum,
not just their separate marginals. -/
namespace ColdStartV13.VisitGainTimeRootOnlySupport
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseKeepLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitImpulseSourceEntropy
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

#print axioms support
#print axioms ends_coeff
#print axioms read_compat
#print axioms pair_law
end
end ColdStartV13.VisitGainTimeRootOnlySupport
