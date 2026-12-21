import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMarkPaid
import ColdStartV13.V0808GainChronologicalDirectRateRead
import ColdStartV13.V0808GainChronologicalJointPaid

/-! The two high marks paid under the original chronological survival
and sampled-length laws, with no extra clock or precision factor. -/
namespace ColdStartV13.V0808GainChronologicalMarkScheduled
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost)
open VisitActualPathHessianPrice (pathRadius)
open VisitCoefficientWeightedTable (weighted)
open VisitActualAngularMixed (correction)
open VisitJointPhaseWhite (Joint)
open VisitTerminalCharts (clip clip_eq clip_meas clip_mem)
open V0808GainAllChartBook (height Material)
open V0808GainMaximumReadback (Path)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainStockScoreChronological (Admissible)
open V0808GainChronologicalJointPaid (Ωcoeff Avcoeff)
open V0808GainAvTail (bill)
open V0808PaidGainHessian (prior)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)
local notation "T" => ℝ×ℝ

theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (step : ℕ)
    (Λ : Measure ((Space d)×(Space d))) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (I : ℝ≥0∞) (ζ : Reduction C.p C.H) (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
      (c : Fin (M C.p (C.H-1))→ℝ),
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → Material C p.start p.clock p.row E c →
    (∀y,(E y).1=y.1) → (∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    (∀ (x z : (Space d)) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z))) →
    let r := pathRadius (C.w p.start p.clock p.row).d
    let D := (lift (d:=d) c).adjoint
    0<r → (∀z,D (atom (Fin.last (N C)) z).2=0) →
    ∀ (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ), (∀i,Measurable (fun s=>u s i)) →
    (∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4) →
    ∀ (k : ℝ→Joint (Space d)→ℝ),Measurable k.uncurry→Admissible Λ k →
    let H := height C
    let ζ₀ := (H ▸ ζ : Reduction C.p ((C.H-1)+1))
    let s' := fun q : T=>clip (1/16) q.1
    let p' := fun q : T=>max 10 q.2
    let b := fun q=>column ζ₀ (s' q) (p' q)
    let w := fun q=>direction ζ₀ (u (s' q)) (s' q) (p' q)
    let F₁ := fun q=>firstMark (prior C) (r^2) D E (k (p' q)) (b q) (w q) (p' q)
    let F₂ := fun q=>secondMark (prior C) (r^2) D E (radial C).symm.toContinuousLinearMap (k (p' q)) (b q)
    let Γ := fun q=>observed Λ ζ (s' q) (p' q) H E
    let F := fun q=>∫⁻y,ENNReal.ofReal (‖F₁ q y‖^2+‖F₂ q y‖^2) ∂Γ q
    let T₀ := bill C step Λ ν I
    Measurable F ∧
    (∫⁻s,∫⁻v,F (s,v) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      (9*(V0808GainSquareBills.P C+Ωcoeff C))*ENNReal.ofReal C.a*T₀ ∧
    (∫⁻s,∫⁻v,F (s,v) ∂bracketMeasure C.L ∂law d step)≤
      (9*(V0808GainSquareBills.A C+Avcoeff C))*ENNReal.ofReal C.a*T₀ := by
  obtain ⟨Amin,hJoint⟩ := V0808GainChronologicalJointPaid.actual
  refine ⟨Amin,?_⟩
  intro d C hA p hStar step Λ _ ν _ hKL I ζ E c hE hI hMat hX hSp hShift hDis r D hr hD u mu hu
    k mk hk H ζ₀ s' p' b w F₁ F₂ Γ F T₀
  let h := C.H-1
  let U := fun q : T=>u (s' q)
  have ms' : Measurable s' := (clip_meas _).comp measurable_fst
  have mU (i : Fin (Total C.p (h+1))) : Measurable (fun q=>U q i) := (mu i).comp ms'
  have hU (q : T) : ∑i,(testedVector C (U q) i)^2≤4 := hu _ (clip_mem (by norm_num) _)
  let V := fun s (_ : ℝ)=>testedVector C (u s)
  have mV (i : Fin (M C.p h)) : Measurable (fun q : T=>V q.1 q.2 i) := by
    let m := N C
    let a := fun (q : T) (j : Fin m)=>
      u q.1 (VisitStackAuxiliaryTreeRestriction.body (p:=C.p) (h:=h) j)
    change Measurable (fun q : T=>@Fin.snoc m (fun _=>ℝ) (a q) 0 i)
    refine Fin.lastCases ?_ (fun j=>?_) i
    · have hLast : (fun q : T=>@Fin.snoc m (fun _=>ℝ) (a q) 0 (Fin.last m))=
          (fun _ : T=>(0:ℝ)) := by
        funext q
        exact Fin.snoc_last (α := fun _ : Fin (m+1)=>ℝ) 0 (a q)
      rw [hLast]
      exact measurable_const
    · have hAt : (fun q : T=>@Fin.snoc m (fun _=>ℝ) (a q) 0 j.castSucc)=
          (fun q : T=>a q j) := by
        funext q
        exact Fin.snoc_castSucc (α := fun _ : Fin (m+1)=>ℝ) 0 (a q) j
      rw [hAt]
      exact (mu (VisitStackAuxiliaryTreeRestriction.body j)).comp
        (measurable_fst : Measurable (Prod.fst : T→ℝ))
  have hV (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p' : ℝ) (_ : 10≤p') :
      ∑i,(V s p' i)^2≤4 := hu s hs
  obtain ⟨hWΩ,hWAv⟩ := V0808GainChronologicalDisplacementPaid.both C H step p.start.property p.clock p.row
    Λ ν hKL I ζ E hE hI.continuous V mV hV hDis k hk
  obtain ⟨hHΩ,hHAv⟩ := hJoint C hA p hStar step Λ ν hKL I ζ E c hE hI hMat k hk
  let WG := fun q=>∫⁻y,ENNReal.ofReal (‖correction (k (p' q)) (b q) (w q) E y‖^2) ∂Γ q
  let HG := fun q=>∫⁻y,ENNReal.ofReal (‖F₂ q y‖^2) ∂Γ q
  let J := V0808GainChronologicalTrueJointPaid.profile C H Λ ζ E D (r^2) k
  have hW (s q : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) :
      WG (s,q)=(∫⁻y,cost E (V s (max 10 q)) (column ζ₀ s (max 10 q))
        (k (max 10 q)) (max 10 q) y ∂observed Λ ζ s (max 10 q) H E) := by
    unfold WG
    dsimp only [b,w,Γ,s',p']
    rw [clip_eq hs]
    apply lintegral_congr
    intro y
    obtain ⟨hS,hP,_⟩ := hk (max 10 q) (le_max_left _ _)
    have hRead := V0808GainChronologicalDirectRateRead.displacement_read C ζ₀ (u s) s
      (le_max_left (10:ℝ) q) (sq_pos_of_pos hr) D E hE hI hX hSp hShift hD
      (k (max 10 q)) hS hP y
    dsimp only at hRead
    rw [hRead]
    rfl
  have hH (s q : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : HG (s,q)≤J s (max 10 q) := by
    unfold HG
    dsimp only [F₂,b,Γ,s',p',J]
    rw [clip_eq hs]
    exact lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _)))
  have hClipW (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16)) :
      (∫⁻s,∫⁻v,WG (s,v) ∂bracketMeasure C.L ∂μ)=
      ∫⁻s,∫⁻q,∫⁻y,cost E (V s (max 10 q)) (column ζ₀ s (max 10 q)) (k (max 10 q))
        (max 10 q) y ∂observed Λ ζ s (max 10 q) H E ∂bracketMeasure C.L ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hs] with s hs
    exact lintegral_congr (fun q=>hW s q hs)
  have hClipH (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16)) :
      (∫⁻s,∫⁻v,HG (s,v) ∂bracketMeasure C.L ∂μ)≤
        ∫⁻s,∫⁻v,J s (max 10 v) ∂bracketMeasure C.L ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hs] with s hs
    exact lintegral_mono (fun q=>hH s q hs)
  let Ω := survivalMeasure d step
  let Av := law d step
  have sΩ : ∀ᵐ s ∂Ω,s∈Icc (0:ℝ) (1/16) := VisitCoefficientNativeOmegaTonelli.survival_support d step
  have sAv : ∀ᵐ s ∂Av,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d step
  have hΩ := V0808GainChronologicalMarkPaid.actual C Λ H ζ U mU hU (sq_pos_of_pos hr)
    D E hE hI hX hD hSp hShift k mk hk Ω ((hClipW Ω sΩ).trans_le hWΩ) ((hClipH Ω sΩ).trans hHΩ)
  have hAv := V0808GainChronologicalMarkPaid.actual C Λ H ζ U mU hU (sq_pos_of_pos hr)
    D E hE hI hX hD hSp hShift k mk hk Av ((hClipW Av sAv).trans_le hWAv) ((hClipH Av sAv).trans hHAv)
  exact ⟨hΩ.1,hΩ.2.trans_eq (by ring),hAv.2.trans_eq (by ring)⟩

end
end ColdStartV13.V0808GainChronologicalMarkScheduled
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMarkScheduled.actual
