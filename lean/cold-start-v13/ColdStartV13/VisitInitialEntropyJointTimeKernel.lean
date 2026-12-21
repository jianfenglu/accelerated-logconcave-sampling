import ColdStartV13.VisitInitialEntropyJointScore
import ColdStartV13.VisitInitialEntropyProductFibreEq
import ColdStartV13.VisitImpulseNativeObservableBorel

namespace ColdStartV13.VisitInitialEntropyJointTest
open Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialEntropyJointScore ColdStartV13.VisitInitialEntropyJointForce
open ColdStartV13.VisitInitialEntropyLiteralSlot ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialZeroFibre
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "A" => ℝ×((ℝ×X)×(X×X))
local notation "J" => Set.prod (Icc (0:ℝ) (1/2)) (univ : Set ((ℝ×X)×(X×X)))

def clipClock (t : ℝ) : ℝ := max 0 (min (1/2) t)

theorem clipClock_continuous : Continuous clipClock :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipClock_mem (t : ℝ) : clipClock t∈Icc (0:ℝ) (1/2) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clipClock_eq {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) : clipClock t=t := by
  unfold clipClock
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- Joint time, actual physical length, retained position, raw root momentum
and normalized old mark, with the native score and native Delta unaltered. -/
theorem continuousOn_actual (C₀ : Data d) :
    ContinuousOn (fun q : A=>literalSlot C₀ q.1 q.2.1.2 q.2.1.1 q.2.2.1 q.2.2.2) J := by
  let T : A→ℝ×(X×X) := fun q=>(q.1,(q.2.1.2,q.2.2.1))
  have hT : Continuous T := continuous_fst.prodMk
    ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hmaps : MapsTo T J (Icc (0:ℝ) (1/2) ×ˢ (univ : Set (X×X))) :=
    fun a ha=>⟨ha.1,mem_univ _⟩
  have hs : Continuous (fun a : A=>a.2.1.1) := continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun a : A=>a.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hδ := (delta_cont C₀).comp hT.continuousOn hmaps
  have hδ' (i : Fin d) : ContinuousOn (fun a : A=>(mark C₀.frame a.1 a.2.1.2 a.2.2.1 .delta) i) J :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hδ
  have hW (i : Fin d) := (tape_cont C₀ i).comp hT.continuousOn hmaps
  have hG (i : Fin d) := (gaussian_cont C₀ i).comp hT.continuousOn hmaps
  have hF : ContinuousOn (fun a : A=>∑ i : Fin d,
      (gaussianScore C₀ a.1 a.2.1.2 a.2.2.1 (true,i)+
        a.2.1.1 * inner ℝ a.2.2.2 (tape (VisitCoefficientConcreteInitial.matrix C₀ a.1)
          (true,i) a.2.1.2 a.2.2.1))*
        (mark C₀.frame a.1 a.2.1.2 a.2.2.1 .delta) i) J :=
    continuousOn_finsetSum _ (fun i _=>
      ((hG i).add (hs.continuousOn.mul (hv.continuousOn.inner (hW i)))).mul (hδ' i))
  exact ENNReal.continuous_ofReal.comp_continuousOn hF.abs

/-- Clipping is only outside the physical time measure support. The theorem
above and clipClock_eq preserve the test at every actual t. -/
theorem measurable_clipped (C₀ : Data d) :
    Measurable (fun q : A=>literalSlot C₀ (clipClock q.1) q.2.1.2 q.2.1.1 q.2.2.1 q.2.2.2) := by
  let T : A→A := fun a=>(clipClock a.1,a.2)
  have hT : Continuous T := (clipClock_continuous.comp continuous_fst).prodMk continuous_snd
  have hmap : MapsTo T univ J := fun a _=>⟨clipClock_mem a.1,mem_univ _⟩
  exact (continuousOn_univ.mp ((continuousOn_actual C₀).comp hT.continuousOn hmap)).measurable

#print axioms continuousOn_actual
#print axioms measurable_clipped
end
end ColdStartV13.VisitInitialEntropyJointTest

namespace ColdStartV13.VisitInitialEntropyJointKernel
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitInitialEntropyOriginalFibre ColdStartV13.VisitInitialEntropyLagPrice
open ColdStartV13.VisitInitialEntropyLiteralSlot ColdStartV13.VisitInitialEntropyJointTest
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitInitialEntropyProductParams
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "A" => ℝ×Param d

/-- Actual retained law and actual physical test, but with its theta-free
literal score identity used to make the clock measurable jointly. -/
def fibre (C₀ : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C₀.p C₀.H) (s₀ : ℝ) (x₀ : X) (p₀ : ℝ) : ℝ≥0∞ :=
  let μ := Λ.condKernel x₀
  let β₀ := gain p₀
  let e₀ := full β₀ (retained C₀.p C₀.H ζ s₀)
  let r := (0:Fin (Total C₀.p C₀.H)).castSucc
  ∫⁻ y,literalSlot C₀ t x₀ s₀ (readBlock r y) (z μ β₀ (normalizedRead β₀ e₀ y))
    ∂(sourceRetainedJoint μ (axis β₀ e₀) β₀).fst

theorem physical_eq (C₀ : Data d) {t : ℝ} (ht : t∈I)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C₀.p C₀.H)
    (s₀ : ℝ) (x₀ : X) {p₀ : ℝ} (hp : 10≤p₀) (θ : X→X≃ᵐX) (hθ : Matches C₀ t θ) :
    absProduct C₀ t Λ ζ s₀ x₀ p₀=fibre C₀ t Λ ζ s₀ x₀ p₀ := by
  rw [VisitInitialEntropyProductFibreEq.actual C₀ ht Λ ζ x₀ s₀ hp θ hθ]
  apply lintegral_congr
  intro y
  exact VisitInitialEntropyLiteralSlot.original C₀ ht θ hθ _ _ _ _

theorem measurable_actual (C₀ : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C₀.p C₀.H) :
    Measurable (fun q : A=>fibre C₀ (clipClock q.1) Λ ζ (s q.2) (x q.2) (p q.2)) := by
  let Y := ArraySpace (Total C₀.p C₀.H+1) d
  obtain ⟨hx,_hp,hs,hβ,hb₀,hb₁,he,hE⟩ := parameters C₀ ζ
  let X₀ : A→X := fun q=>x q.2
  let B₀ : A→ℝ := fun q=>β q.2
  let E₀ : A→Fin (Total C₀.p C₀.H+1)→ℝ := fun q=>e C₀ ζ q.2
  have hx₀ : Measurable X₀ := hx.comp measurable_snd
  have hb : Measurable B₀ := hβ.comp measurable_snd
  have he₀ (j : Fin (Total C₀.p C₀.H+1)) : Measurable (fun q=>E₀ q j) :=
    (he j).comp measurable_snd
  let K : Kernel A X := Λ.condKernel.comap X₀ hx₀
  let r := (0:Fin (Total C₀.p C₀.H)).castSucc
  let F := fun u : A×Y=>literalSlot C₀ (clipClock u.1.1) (X₀ u.1) (s u.1.2)
    (readBlock r u.2) (z (K u.1) (B₀ u.1) (normalizedRead (B₀ u.1) (E₀ u.1) u.2))
  have hBpos (q : A) : 0<B₀ q := hb₀ q.2
  have hBlt (q : A) : (B₀ q)^2<1 := hb₁ q.2
  have hLen (q : A) : (∑ j,E₀ q j^2)=(B₀ q)^2 := hE q.2
  have hRead : Measurable (fun u : A×Y=>normalizedRead (B₀ u.1) (E₀ u.1) u.2) :=
    read_joint B₀ hb E₀ he₀
  have hZ : Measurable (fun u : A×Y=>z (K u.1) (B₀ u.1) (normalizedRead (B₀ u.1) (E₀ u.1) u.2)) :=
    (z_joint K B₀ hb hBlt).comp (measurable_fst.prodMk hRead)
  let P : A×Y→ℝ×((ℝ×X)×(X×X)) := fun u=>
    (u.1.1,((s u.1.2,X₀ u.1),
      (readBlock r u.2,z (K u.1) (B₀ u.1) (normalizedRead (B₀ u.1) (E₀ u.1) u.2))))
  have hSX : Measurable (fun u : A×Y=>(s u.1.2,X₀ u.1)) :=
    (hs.comp (measurable_snd.comp measurable_fst)).prodMk (hx₀.comp measurable_fst)
  have hRoot : Measurable (fun u : A×Y=>readBlock r u.2) :=
    (readBlock r).continuous.measurable.comp measurable_snd
  have hP : Measurable P := (measurable_fst.comp measurable_fst).prodMk (hSX.prodMk (hRoot.prodMk hZ))
  let L : ℝ×((ℝ×X)×(X×X))→ℝ≥0∞ :=
    fun q=>literalSlot C₀ (clipClock q.1) q.2.1.2 q.2.1.1 q.2.2.1 q.2.2.2
  have hL : Measurable L := measurable_clipped C₀
  have hF : Measurable F := by
    change Measurable (L ∘ P)
    exact hL.comp hP
  let H : A→ℝ≥0∞ := fun q=>
    ∫⁻ y,F (q,y) ∂(sourceRetainedJoint (K q) (axis (B₀ q) (E₀ q)) (B₀ q)).fst
  have hH : Measurable H :=
    VisitImpulseNativeObservableBorel.integral K B₀ hb hBpos hBlt E₀ he₀ hLen F hF
  change Measurable H
  exact hH

#print axioms physical_eq
#print axioms measurable_actual
end
end ColdStartV13.VisitInitialEntropyJointKernel
