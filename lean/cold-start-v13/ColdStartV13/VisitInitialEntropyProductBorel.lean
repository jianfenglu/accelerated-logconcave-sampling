import ColdStartV13.VisitInitialEntropyRawProductMeas
import ColdStartV13.VisitInitialEntropyProductFibreEq
import ColdStartV13.VisitImpulseNativeObservableBorel
import ColdStartV13.VisitTerminalPhysicalPath

namespace ColdStartV13.VisitInitialEntropyProductBorel
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitInitialEntropyLagPrice ColdStartV13.VisitInitialEntropyCompactLag
open ColdStartV13.VisitInitialEntropyCompactColumn ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitInitialEntropyProductParams
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) :
    Measurable (fun u : (ℝ×X)×ℝ=>absProduct C t Λ ζ (clip (1/16) u.1.1) u.1.2 (max 10 u.2)) := by
  let A := Param d
  let Y := ArraySpace (Total C.p C.H+1) d
  obtain ⟨hx,_hp,hs,hβ,hb₀,hb₁,he,hE⟩ := parameters C ζ
  let K : Kernel A X := Λ.condKernel.comap x hx
  let r := (0:Fin (Total C.p C.H)).castSucc
  let F := fun u : A×Y=>slotProduct C t (x u.1) (s u.1) θ (readBlock r u.2)
    (z (K u.1) (β u.1) (normalizedRead (β u.1) (e C ζ u.1) u.2))
  have hR : Measurable (fun u : A×Y=>normalizedRead (β u.1) (e C ζ u.1) u.2) := read_joint β hβ (e C ζ) he
  have hZ : Measurable (fun u : A×Y=>z (K u.1) (β u.1) (normalizedRead (β u.1) (e C ζ u.1) u.2)) :=
    (z_joint K β hβ hb₁).comp (measurable_fst.prodMk hR)
  let P : A×Y→(ℝ×X)×(X×X) := fun u=>
    ((s u.1,x u.1),(readBlock r u.2,z (K u.1) (β u.1) (normalizedRead (β u.1) (e C ζ u.1) u.2)))
  have hX : Measurable (fun u : A×Y => (s u.1,x u.1)) :=
    (hs.comp measurable_fst).prodMk (hx.comp measurable_fst)
  have hRead : Measurable (fun u : A×Y=>readBlock r u.2) :=
    (readBlock r).continuous.measurable.comp measurable_snd
  have hP : Measurable P := hX.prodMk (hRead.prodMk hZ)
  let L : (ℝ×X)×(X×X)→ℝ≥0∞ := fun y=>slotProduct C t y.1.2 y.1.1 θ y.2.1 y.2.2
  have hL : Measurable L := (VisitInitialEntropyRawProductMeas.joint C ht θ hθ).measurable
  have hF : Measurable F := by
    change Measurable (L ∘ P)
    exact hL.comp hP
  let H : A→ℝ≥0∞ := fun q=>
    ∫⁻ y,F (q,y) ∂(sourceRetainedJoint (K q) (axis (β q) (e C ζ q)) (β q)).fst
  have hH : Measurable H :=
    VisitImpulseNativeObservableBorel.integral K β hβ hb₀ hb₁ (e C ζ) he hE F hF
  have hEq : (fun q : A=>absProduct C t Λ ζ (s q) (x q) (p q))=H := by
    funext q
    exact VisitInitialEntropyProductFibreEq.actual C ht Λ ζ (x q) (s q)
      (p:=p q) (le_max_left _ _) θ hθ
  change Measurable (fun q : A=>absProduct C t Λ ζ (s q) (x q) (p q))
  rw [hEq]
  exact hH

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyProductBorel
