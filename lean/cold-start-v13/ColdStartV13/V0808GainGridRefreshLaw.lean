import ColdStartV13.VisitCoefficientFreshRefresh
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitCoefficientNativeChartData
import ColdStartV13.VisitCoefficientActiveBudget

/-! Exact zero-coefficient Gaussian refresh, preserving the unknown
full array and selecting only the original two untouched W/G ports. -/
namespace ColdStartV13.V0808GainGridRefreshLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem refresh_meas {m : ℕ} (j : Fin m) : Measurable (fun v : ArraySpace m d×X=>refresh j v.2 v.1) := by
  unfold refresh VisitRankOneGaussian.replaceProjection
  fun_prop

theorem two {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0<β) (hb' : β^2<1)
    (e : Fin m→ℝ) (he : (∑ k,e k^2)=β^2) (i j : Fin m) (hi : e i=0) (hj : e j=0)
    (G : ArraySpace m d→ℝ≥0∞) (hG : Measurable G) :
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂L) = ∫⁻ y,∫⁻ w,∫⁻ g,G (refresh j g (refresh i w y)) ∂stdGaussian X ∂stdGaussian X ∂L := by
  intro L
  let f := fun y=>∫⁻ g,G (refresh j g y) ∂stdGaussian X
  have hf : Measurable f := (hG.comp (refresh_meas j)).lintegral_prod_right'
  exact (expectation μ hb hb' e he j hj G hG).trans (expectation μ hb hb' e he i hi f hf)

def double {p H : ℕ} (j : Fin (size p H)) (w g : X) (y : ArraySpace (Total p H+1) d) :=
  refresh (active j).castSucc g (refresh (noise j).castSucc w y)

theorem values (C : Data d) (x : X) (i : Root C.p) (a : Prefix C.p C.H) (w g : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let z := double j w g y
    center C.frame x i.val l z=center C.frame x i.val l y ∧ readBlock (noise j).castSucc z=w ∧ readBlock (active j).castSucc z=g := by
  intro j l z
  have h₁ : (active j).castSucc≠(noise j).castSucc := fun h=>
    VisitCoefficientBlockExtraction.noise_ne_active j (Fin.castSucc_injective _ h.symm)
  refine ⟨?_,?_,refresh_read _ _ _⟩
  · apply actual_center C.frame x _ _ j i.val l (slot_at C i a)
    intro k hk hn
    simp only [keep_block,z,double,refresh_other _ _ (fun h=>hk (Fin.castSucc_injective _ h)),
      refresh_other _ _ (fun h=>hn (Fin.castSucc_injective _ h))]
  · exact (refresh_other _ _ h₁.symm _ _).trans (refresh_read _ _ _)

theorem local_zero (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (G : ArraySpace (Total C.p C.H+1) d→ℝ≥0∞) (hG : Measurable G) :
    let β := gain p
    let j := nodeSlot C i a
    let e := full β (localRetained ζ j s 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,G y ∂law) = ∫⁻ y,∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X ∂law := by
  intro β j e law
  obtain ⟨hb,_,hb'⟩ := physical_gain hp
  have hm := (VisitCoefficientPhysicalPath.local_path (p:=C.p) C.p1 ζ j hs (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by simp) (VisitTerminalPhysicalPath.bound hp)).1
  have hg : e (active j).castSucc=0 := by simp only [e,full,Fin.lastCases_castSucc,localRetained,ite_true,zero_mul]
  exact two μ hb hb' e hm (noise j).castSucc (active j).castSucc (zero_W ζ j s 0 β) hg G hG

end
end ColdStartV13.V0808GainGridRefreshLaw
