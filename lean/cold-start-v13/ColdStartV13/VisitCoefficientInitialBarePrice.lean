import ColdStartV13.VisitCoefficientInitialBareMotion
namespace ColdStartV13.VisitCoefficientInitialBarePrice
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSliceBudget
open ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem zprice (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let v := fun y=>z μ β (normalizedRead β e y)
    (∫⁻ y,ENNReal.ofReal (supportedPrice (gibbs (scaledPotential C.U C.a)) C.frame t x (zslot C y) (v y)) ∂law)≤
      3*billRows C t u μ x ζ s p := by
  intro β e law v
  obtain ⟨_,_,hβ⟩ := physical_gain hp
  let F := fun j y=>ENNReal.ofReal (hrow C t u x j y (v y))
  have hv := (column_cont μ (β:=β) hβ none).comp (normalizedRead β e).continuous
  have hf (j : C.Idx) : Measurable (F j) := (one_cont C ht u x j v hv).measurable.ennreal_ofReal
  have nn (j y) : 0≤hrow C t u x j y (v y) := nonneg C ht u x j y (v y)
  have hu (j) : (∫⁻ y,F j y ∂law)≤rowCost C t u μ x ζ s p j := by
    apply le_trans _ (le_of_eq (native_cost C t u μ x ζ hs hp j))
    apply lintegral_mono
    intro y
    let g := fun k=>ENNReal.ofReal (hrow C t u x j y (column μ β (normalizedRead β e y) k))
    exact single_le_sum (f:=g) (fun _ _=>bot_le) (mem_univ none)
  let w := ENNReal.ofReal (t^2)
  calc
    _ = ∫⁻ y,(∑ i : Root C.p,F (root C i) y)+F (some none) y+w*F none y ∂law := by
      apply lintegral_congr;intro y
      rw [price_exact C t u x y (v y),ENNReal.ofReal_add
        (add_nonneg (sum_nonneg (fun i _=>nn (root C i) y)) (nn (some none) y)) (mul_nonneg (sq_nonneg _) (nn none y)),
        ENNReal.ofReal_add (sum_nonneg (fun i _=>nn (root C i) y)) (nn _ y),
        ENNReal.ofReal_sum_of_nonneg (fun i _=>nn (root C i) y),ENNReal.ofReal_mul (sq_nonneg _)]
    _ = (∑ i : Root C.p,∫⁻ y,F (root C i) y ∂law)+(∫⁻ y,F (some none) y ∂law)+w*(∫⁻ y,F none y ∂law) := by
      have hm := Finset.measurable_sum univ (fun (i : Root C.p) _=>hf (root C i))
      have hm2 : Measurable (fun y=>(∑ i : Root C.p,F (root C i) y)+F (some none) y) := hm.add (hf _)
      rw [lintegral_add_left hm2,lintegral_add_left hm,lintegral_finsetSum _ (fun _ _=>hf _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := (add_le_add (add_le_add (sum_le_sum (fun i _=>hu (root C i))) (hu (some none))) (mul_le_mul_right (hu none) w)).trans
      (initial_augmented C t _)

theorem raw (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (f : Field)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let a := retained C.p C.H ζ s
    let e := full β a
    let h := tangent β a (bare C.p C.H ζ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (∑ k,(motion μ β e h (elem C t x f) k y)^2) ∂law)≤
      ENNReal.ofReal ((coeff C)^2*C.a)*(3*billRows C t u μ x ζ s p) := by
  intro β a e h law
  let v := fun y=>z μ β (normalizedRead β e y)
  let M := fun y=>supportedPrice (gibbs (scaledPotential C.U C.a)) C.frame t x (zslot C y) (v y)
  have hC : 0≤(coeff C)^2*C.a := mul_nonneg (sq_nonneg _) C.pars.1.le
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal ((coeff C)^2*C.a)*ENNReal.ofReal (M y) ∂law := by
      apply lintegral_mono;intro y
      change ENNReal.ofReal (∑ k,(motion μ β e h (elem C t x f) k y)^2) ≤ ENNReal.ofReal ((coeff C)^2*C.a)*ENNReal.ofReal (M y)
      have hvect := vector C ht x f ζ μ (β:=β) (s:=s) y
      change (∑ k,(motion μ β e h (elem C t x f) k y)^2)=‖_‖^2 at hvect
      rw [hvect,←ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      have hh := first C ht x (zslot C y) f (v y)
      change ‖_‖≤coeff C*Real.sqrt (C.a*M y) at hh
      have hM : 0≤M y := by
        rw [show M y=_ from price_exact C t u x y (v y)]
        exact add_nonneg (add_nonneg (sum_nonneg (fun _ _=>nonneg C ht u x _ y _)) (nonneg C ht u x _ y _))
          (mul_nonneg (sq_nonneg _) (nonneg C ht u x _ y _))
      have hh2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      rw [mul_pow,Real.sq_sqrt (mul_nonneg C.pars.1.le hM)] at hh2
      exact hh2.trans_eq (by ring)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (zprice C ht u μ x ζ hs hp) _
end
end ColdStartV13.VisitCoefficientInitialBarePrice
#print axioms ColdStartV13.VisitCoefficientInitialBarePrice.raw
