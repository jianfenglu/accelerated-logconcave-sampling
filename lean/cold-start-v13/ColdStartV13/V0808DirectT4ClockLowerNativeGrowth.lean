import ColdStartV13.V0808DirectT4ClockLowerNativeBorel
import ColdStartV13.V0808DirectT4ClockLowerSplit
import ColdStartV13.V0808DirectT4ClockCanonicalPhase

/-! Full lower-clock score growth on the original canonical padded tape.
The carrier is exactly the erased-spare image; the physical likelihood
and its chart are unchanged. Only p↦max 10 p is used off support. -/
namespace ColdStartV13.V0808DirectT4ClockLowerNativeGrowth
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.ScheduledComparisonLaw (length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass carrier)
open ColdStartV13.V0808MixedHeldNativeScheduledJetRead (insertSpare inverseRow inverse_read)
open ColdStartV13.V0808MixedT4NativeQ (f w)
open ColdStartV13.V0808MixedT4NativeLowerSections (pinned_factor)
open ColdStartV13.V0808DirectT4ClockCanonicalPhase (actual)
open ColdStartV13.V0808DirectT4ClockLowerRead (physical col spare chart)
open ColdStartV13.V0808DirectT4ClockLowerScoreCore (pull pull_norm transport)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_C2)
open ColdStartV13.V0808DirectT4ClockLowerSplit (native_split)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "P" => Joint X
local notation "Z" => X × X

def ℓ (D : Inputs d) (p : ℝ) (y : P) : ℝ :=
  Real.log (likelihood D.C D.depth D.ξ D.hist D.step p y)

theorem real_spare_score (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (a : D.Erased) (ha : peek D.spare ((0:X),a)=0)
    {p : ℝ} (hp : 10≤p) :
    w D E t a p =
      pull (spare (d:=d) D.spare (col D p)) ∘ fderiv ℝ (ℓ D p) ∘ physical E D.spare (col D p) a := by
  obtain ⟨hE,hEi,_⟩ := chart D.C ht D.root E he
  have hn : 0<D.count := by simp [Inputs.count,paddedRows]
  have hij : D.root≠D.spare := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  obtain ⟨hKeep,hShift⟩ := V0808InitialPhysicalSpareFixed.actual D.root D.spare hij
    (fun x z=>initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) E he
  obtain ⟨rp,hF⟩ := pinned_factor D hξ hpaths ht hp E he hE hEi
  let k := likelihood D.C D.depth D.ξ D.hist D.step p
  let b := col D p
  let R := physical E D.spare b a
  let S := spare (d:=d) D.spare b
  let B := sideMass D.spare (f D E p) a
  have hB : 0<B := by
    change 0<sideMass D.spare (f D E p) a
    rw [←hF]
    exact rp.sideMassPos a
  have hRaw : f D E p=obs E (raw k b) := by
    unfold f
    rw [max_eq_right hp]
    rfl
  obtain ⟨hK,hKP,_⟩ :=
    (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  have hLog : Differentiable ℝ (ℓ D p) :=
    (hK.log (fun y=>(hKP y).ne')).differentiable (by norm_num)
  have hE' := hE.differentiable (by norm_num)
  have hEi' := hEi.differentiable (by norm_num)
  have hG := (log_C2 D hξ hpaths E ht he hE hEi (p,a)).differentiable (by norm_num)
  funext z
  change momScore (G D E t (p,a)) z=(toDual ℝ X).symm ((fderiv ℝ (ℓ D p) (R z)).comp S)
  rw [momScore_eq_gradient _ _ (hG z)]
  obtain ⟨C,hC⟩ := native_split E hE' hEi' D.spare hShift hKeep k hKP b a ha
    (D.heatField t a) hB z.1
  have hSlice : (fun o : X=>G D E t (p,a) (z.1,o))=fun o=>C+ℓ D p (R (z.1,o)) := by
    funext o
    change Real.log (f D E p (restore D.spare (a,(z.1,o)))/B) +
      D.heatField t a z.1-Real.log (VisitComplementDensity.stdDensity o)=_
    rw [hRaw]
    exact congrFun hC o
  have hAffine : (fun o : X=>R (z.1,o))=fun o=>readL b (inverseRow E a z.1)+S o := by
    funext o
    have hRestore : restore D.spare (a,(z.1,o))=insertSpare D.spare a z.1 o :=
      Prod.ext (add_zero z.1).symm rfl
    have hInv : E.symm (insertSpare D.spare a z.1 o)=inverseRow E a z.1+atom D.spare o :=
      (inverse_read E hEi' D.spare hShift a z.1 o).1
    change readL b (E.symm (restore D.spare (a,(z.1,o))))=_
    rw [hRestore,hInv,map_add]
    rfl
  have hR : HasFDerivAt (fun o : X=>R (z.1,o)) S z.2 := by
    rw [hAffine]
    exact S.hasFDerivAt.const_add _
  have hD := ((hLog (R z)).hasFDerivAt.comp
      (f:=fun o : X=>R (z.1,o)) (g:=ℓ D p) z.2 hR).const_add C
  rw [hSlice]
  change (toDual ℝ X).symm (fderiv ℝ (fun o=>C+ℓ D p (R (z.1,o))) z.2)=_
  have hD' : fderiv ℝ (fun o=>C+ℓ D p (R (z.1,o))) z.2=
      (fderiv ℝ (ℓ D p) (R z)).comp S := hD.fderiv
  exact congrArg (fun L : X→L[ℝ]ℝ=>(toDual ℝ X).symm L) hD'

theorem fixed_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (a : D.Erased) (ha : peek D.spare ((0:X),a)=0) :
    ∃ B : ℝ,0≤B ∧ ∃ n : ℕ, ∀ p,
      ContDiff ℝ 2 (w D E t a p) ∧ ∀ z,
        ‖w D E t a p z‖≤B*(1+‖z‖)^n ∧
        ‖fderiv ℝ (w D E t a p) z‖≤B*(1+‖z‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ (w D E t a p)) z‖≤B*(1+‖z‖)^n := by
  let μ := scheduledPreNoise D.C.frame D.depth D.ξ D.hist D.step
  let b := length (D.hist D.step).1 (D.hist D.step).2
  let : IsProbabilityMeasure μ := inferInstance
  have hb : 0<b := length_pos _ _
  obtain ⟨M,hM,n,hL⟩ := V0808DirectT4ClockCanonicalPhase.actual μ hb hξ
  obtain ⟨K,hK,hR⟩ := V0808DirectT4ClockLowerRead.actual D ht E he a
  refine ⟨M*(1+K)^n*(K+K^2+K^3),by positivity,n,fun p=>?_⟩
  let p₀ := max 10 p
  have hp₀ : 10≤p₀ := le_max_left _ _
  have hpClip : w D E t a p=w D E t a p₀ := by
    unfold w f
    rw [max_eq_right hp₀]
  rw [hpClip,real_spare_score D hξ hpaths E ht he a ha hp₀]
  let R := physical E D.spare (col D p₀) a
  let S := spare (d:=d) D.spare (col D p₀)
  obtain ⟨hR2,hS,hRG⟩ := hR p₀ hp₀
  obtain ⟨hL2,hLG⟩ := hL p₀ hp₀
  exact transport (fderiv ℝ (ℓ D p₀)) R (pull S) hL2 hR2 n hM hK hLG hRG
    ((pull_norm S).trans hS)

/-- The smoothness and three ambient norm bounds on the genuine high
erased-side law, not a pointwise conditional moment of the upper score. -/
theorem original_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) :
    ∀ᵐ a ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
      ∃ B : ℝ,0≤B ∧ ∃ n : ℕ, ∀ p,
        ContDiff ℝ 2 (w D E t a p) ∧ ∀ z,
          ‖w D E t a p z‖≤B*(1+‖z‖)^n ∧
          ‖fderiv ℝ (w D E t a p) z‖≤B*(1+‖z‖)^n ∧
          ‖fderiv ℝ (fderiv ℝ (w D E t a p)) z‖≤B*(1+‖z‖)^n :=
  (carrier D.spare (D.fullLaw E v)).mono (fun a ha=>fixed_side D hξ hpaths E ht he a ha)

end
end ColdStartV13.V0808DirectT4ClockLowerNativeGrowth
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeGrowth.real_spare_score
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeGrowth.fixed_side
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeGrowth.original_side
