import ColdStartV13.VisitImpulseNativeLagBill
import ColdStartV13.VisitPostChartTapeRank
import ColdStartV13.VisitCoefficientLocalOmega

namespace ColdStartV13.VisitImpulseScheduledTreeCard
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws
open private preparationBudget from ColdStartV13.VisitFullArithmeticCore

/-- Keep the n^K bound in the checked scheduled preparation bill,
before its looser dyadic conversion. In particular the exact
full entropy tree has at most q⁻¹ slots, with no dimensional factor. -/
theorem card_native {A K s:ℕ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hcut:A^2≤K) :
    Fintype.card (N (s*A) (K/2-1))≤Precision.n A K^K := by
  have hcnt := preparationBudget (d:=1) hA hK hdy hcut (by decide)
  have hh := VisitPostChartTapeRank.card (s*A) (K/2-1)
  have hk : K/2-1+1=K/2 := by omega
  change Fintype.card (N (s*A) (K/2-1))≤(physicalWeights (s*A) (K/2-1+1)).length+1 at hh
  have hh' := hh.trans_eq (congrArg (fun j=>(physicalWeights (s*A) j).length+1) hk)
  dsimp only at hcnt
  omega

end ColdStartV13.VisitImpulseScheduledTreeCard
#print axioms ColdStartV13.VisitImpulseScheduledTreeCard.card_native

namespace ColdStartV13.VisitImpulseNativeLagOmega
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitCoefficientOmegaPrice
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Nod" => VisitTerminalAllNodeTape.N

def root (C : Data d) (v : Nod C.p (C.H-1)) : Root C.p :=
  ⟨v.val.2.1,v.property.2⟩
def address (C : Data d) (v : Nod C.p (C.H-1)) : Prefix C.p C.H :=
  ⟨⟨v.val.1.val,v.property.1⟩,v.val.2.2⟩

theorem literal_address (C : Data d) (v : Nod C.p (C.H-1)) :
    (root C v).val=v.val.2.1 ∧
      List.ofFn (address C v).2=VisitLocalActualRayEnvelope.rayPath v.val := ⟨rfl,rfl⟩

/-- Exactly the entropy hhat/r Hilbert square conditional on the
physical X, under the common original retained-array law. -/
def row (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s : ℝ) (x : X) (p : ℝ) : ℝ≥0∞ :=
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := VisitCoefficientJointHessianPrice.gain p
  let e := full β (retained C.p C.H ζ s)
  let μ := Λ.condKernel x
  ∫⁻ y,(let α := center C.frame x i.val l y
         let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
         let Θ := fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)
         let h := hhatCLM Θ (VisitImpulseNativeNonzeroAdjoint.pA μ β e j y) z
         ENNReal.ofReal (‖r⁻¹ • h.comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2))
    ∂(sourceRetainedJoint μ (axis β e) β).fst

theorem avg_row (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞)
    (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H) :
    avg C step Λ (row C u Λ i a ζ) ≤
      2*avg C step Λ (energy C u i a false .lag Λ ζ 0)+
      (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos := by
  have h : avg C step Λ (row C u Λ i a ζ)≤avg C step Λ (energy C u i a false .lag Λ ζ 1) := by
    unfold avg
    apply lintegral_mono
    intro s
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro p
    have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
      funext k
      simp [localRetained]
    simpa only [row,he] using
      (native_energy C u Λ x i a ζ (s:=s) (p:=max 10 p) (le_max_left _ _))
  exact h.trans (VisitCoefficientLocalOmega.actual C step ht u Λ ν hKL Ipos ζ i a false .lag)

theorem card_price (C : Data d) :
    (Fintype.card (Nod C.p (C.H-1)):ℝ≥0∞)≤ENNReal.ofReal C.q⁻¹ := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hn : Fintype.card (Nod C.p (C.H-1))≤Precision.n C.A C.k^C.k :=
    VisitImpulseScheduledTreeCard.card_native hA C.k16 rfl C.cut
  have hr : (Fintype.card (Nod C.p (C.H-1)):ℝ)≤C.q⁻¹ := by
    rw [Data.q,Precision.q,inv_inv,←Nat.cast_pow]
    exact_mod_cast hn
  simpa only [ENNReal.ofReal_natCast] using (ENNReal.ofReal_le_ofReal hr)

/-- Finite sum of the actual Ω precision/length averages over the
entire scheduled entropy tree. The cardinal is charged exactly once
by q⁻¹ from the native tree, not a new per-fibre slack. The genuine
Gaussian-origin sum is kept in input units for its native Fit bound. -/
theorem all_rows (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    (∑ j : Nod C.p (C.H-1),avg C step Λ (row C u Λ (root C j) (address C j) ζ)) ≤
      2*(∑ j : Nod C.p (C.H-1),avg C step Λ
        (energy C u (root C j) (address C j) false .lag Λ ζ 0))+
      (ENNReal.ofReal C.q⁻¹*(4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)))*
        bill C step Λ ν Ipos := by
  let E := fun j : Nod C.p (C.H-1)=>avg C step Λ
    (energy C u (root C j) (address C j) false .lag Λ ζ 0)
  let K := 4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)
  let b := bill C step Λ ν Ipos
  calc
    _ ≤ ∑ j : Nod C.p (C.H-1),(2*E j+K*b) := by
      apply Finset.sum_le_sum
      intro j _
      exact avg_row C step ht u Λ ν hKL Ipos ζ (root C j) (address C j)
    _ = 2*(∑ j,E j)+(Fintype.card (Nod C.p (C.H-1)):ℝ≥0∞)*(K*b) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      change 2*(∑ j,E j)+(Fintype.card (Nod C.p (C.H-1)):ℝ≥0∞)*(K*b) ≤
        2*(∑ j,E j)+(ENNReal.ofReal C.q⁻¹*K)*b
      rw [mul_assoc (ENNReal.ofReal C.q⁻¹) K b]
      gcongr
      exact card_price C

end
end ColdStartV13.VisitImpulseNativeLagOmega
#print axioms ColdStartV13.VisitImpulseNativeLagOmega.literal_address
#print axioms ColdStartV13.VisitImpulseNativeLagOmega.avg_row
#print axioms ColdStartV13.VisitImpulseNativeLagOmega.card_price
#print axioms ColdStartV13.VisitImpulseNativeLagOmega.all_rows

