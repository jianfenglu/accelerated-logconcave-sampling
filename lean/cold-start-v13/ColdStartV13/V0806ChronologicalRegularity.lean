import ColdStartV13.V0806InitialAllDensityJets
import ColdStartV13.VisitStackBoundedRealized
import ColdStartV13.VisitNativeTraceReinsertion

/-! All derivative orders of an actual, already selected chronological
chart, jointly with the literal incoming density. We identify charts as
equivalences before transporting any density. Constants here may depend
on the fixed parameters; these bounds do not replace the numerical score
fourth estimate. -/
namespace ColdStartV13.V0806ChronologicalRegularity
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackBoundedRealized (realized_bounded)
open ColdStartV13.VisitStackBoundedTriangular (chart_bounded)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet clm chain plus)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTraceExtension (replace)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped NNReal ContDiff
noncomputable section
variable {d m n h : ℕ}
local notation "X" => Space d

def Regular (C : State d m≃State d m) : Prop :=
  ∀ k : ℕ,FiniteJet k C ∧ FiniteJet k C.symm

/-- The unchanged columns of a fitted tape are added and removed by
continuous linear maps, so do not lose any positive-order envelope. -/
theorem actual (D : Data d) (R : Radii n) (P : Program X n) (hp : Realized D.frame D.p1 R P)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (he : ∀z,e z=VisitStackScaledPath.chart P z) : Regular (chart r hr e) := by
  intro k
  have hA : 90≤D.A := by have := D.hA; omega
  obtain ⟨e',hfit,_,hC,hI,hBC,hBI⟩ := chart_bounded P
    (realized_bounded hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode hp k)
  have eq : e'=e := Equiv.ext (fun z=>(hfit z).trans (he z).symm)
  subst e'
  let Q := r.pack (d:=d)
  let I := r.fill (d:=d)
  let T := Tape X n
  let S := State d m
  let N := -(ContinuousLinearMap.id ℝ T)
  let D₀ := ContinuousLinearMap.id ℝ S
  have negQ : FiniteJet k (fun x=> -(Q x)) := chain (f:=Q) (g:=N) (clm k Q) (clm k N)
  have body (f : T→T) (hf : FiniteJet k f) : FiniteJet k (replace Q I f) := by
    let u := f ∘ Q
    let v := fun x=> -(Q x)
    have hs := plus (f:=u) (g:=v) (chain (f:=Q) (g:=f) (clm k Q) hf) negQ
    have hb := plus (f:=D₀) (g:=I ∘ (u+v)) (clm k D₀) (chain (f:=u+v) (g:=I) hs (clm k I))
    change FiniteJet k (fun x=>x+I (f (Q x)+ -(Q x))) at hb
    change FiniteJet k (fun x=>x+I (f (Q x)-Q x))
    simpa only [sub_eq_add_neg] using hb
  exact ⟨body e ⟨hC,hBC⟩,body e.symm ⟨hI,hBI⟩⟩

/-- Native β=1 history and its entire tagged array, and the finite-p
retained history at all p≥10, pushed through this very same chart. -/
def Densities (D : Data d) (C : State d (M D.p h)≃State d (M D.p h)) : Prop :=
  ∀(history : ℕ→ℝ×ℝ) (j time : ℕ) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows D.p (h+1) (size D.p h) g₁ g₂).length→ℝ),
    (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let ξ := Precision.ξ D.A D.k D.κ
    let hh := congrArg (·+1) (paddedRows_length D.p (h+1) (size D.p h) g₁ g₂)
    let μ := reindex hh (inputLaw D.frame h ξ history j (h+1) (size D.p h) time g₁ g₂ (paths D.p h) ζ)
    (∃ f : State d (M D.p h)→ℝ, μ.map C=densityLaw (vol d (M D.p h)) f ∧
      (∀z,0<f z) ∧ ContDiff ℝ ω f ∧ TameRatio f 1 ∧
      (∀ k,∃ K≥1,∀z,‖iteratedFDeriv ℝ k f z‖≤K*(1+‖z‖)^((k+1)*k)*f z) ∧
      V0806RetainedGaussianTails.Retained (μ.map C) volume f (fun k=>(k+1)*k)) ∧
    ∀{p : ℝ},10≤p →
      let ν := reindex hh (rawLaw D.frame h ξ history j (h+1) (size D.p h) time g₁ g₂ (paths D.p h) ζ p)
      ∃ f : State d (M D.p h)→ℝ, ν.map C=densityLaw (vol d (M D.p h)) f ∧
        (∀z,0<f z) ∧ ContDiff ℝ ω f ∧ TameRatio f 1 ∧
        (∀ k,∃ K≥1,∀z,‖iteratedFDeriv ℝ k f z‖≤K*(1+‖z‖)^((k+1)*k)*f z) ∧
        V0806RetainedGaussianTails.Retained (ν.map C) volume f (fun k=>(k+1)*k)

private theorem tame_priced (C : State d m→State d m) (hC : FiniteJet 2 C) :
    Priced C := by
  obtain ⟨M,hM,hB⟩ := hC.2
  let B : NNReal := ⟨M,zero_le_one.trans hM⟩
  have hL (x : State d m) : ‖fderiv ℝ C x‖₊≤B := by
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ C x‖≤M
    rw [←norm_iteratedFDeriv_one]
    exact hB 1 (by norm_num) (by norm_num) x
  have hDL (x : State d m) : ‖fderiv ℝ (fderiv ℝ C) x‖≤(B:ℝ) := by
    rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hB 2 (by norm_num) le_rfl x
  exact Priced.of_bound (hC.1.of_le (by simp))
    (lipschitzWith_of_nnnorm_fderiv_le (hC.1.differentiable (by simp)) hL) hDL

set_option maxHeartbeats 700000 in
theorem densities (D : Data d) (C : State d (M D.p h)≃State d (M D.p h))
    (hC : Regular C) : Densities D C := by
  intro history j time a b ζ hζ hζ' ξ hh μ
  have hξ : 0<ξ := by
    change 0<(1/32:ℝ)*Real.sqrt (Precision.m D.A D.k D.κ)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Precision.m_pos (by have := D.k16;omega)
      (zero_le_one.trans D.hk)))
  let hF : ContDiff ℝ 3 C := (hC 0).1.1.of_le (by simp)
  let hI : ContDiff ℝ 3 C.symm := (hC 0).2.1.of_le (by simp)
  let pF := tame_priced C (hC 2).1
  let pI := tame_priced C.symm (hC 2).2
  constructor
  · have hRaw := VisitNativeUnitTameDensity.raw D.frame h hξ history j (h+1) (size D.p h) time
      D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ'
    have hT := V0806InitialDensityEnvelope.pushed μ C hF hI pF pI
      (V0806InitialDensityEnvelope.reindexed hh _ hRaw)
    exact V0806InitialAllDensityJets.upgrade μ C hC hT
      (VisitTerminalNativeAllDensityJets.idx hh _ (VisitTerminalTaggedInputLogJets.actual D.frame h
        hξ history j (h+1) (size D.p h) time D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ'))
  · intro p hp ν
    obtain ⟨f,hf,hS,_,⟨K,hK,hRat⟩,B,c,L,b',hB,hc,hL,hb',hUp,hLo⟩ :=
      VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds D.frame h hξ history j (h+1) (size D.p h)
        time D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ' hp
    have ht : TameRatio f 1 := ⟨hS.of_le (by norm_num),B,L,c,b',K,
      hB,hL,hc,hb',hK.le,hUp,hLo,fun x=>by simpa only [pow_one] using hRat x⟩
    have hT := V0806InitialDensityEnvelope.pushed ν C hF hI pF pI
      (V0806InitialDensityEnvelope.reindexed hh _ ⟨f,hf,hS,ht⟩)
    exact V0806InitialAllDensityJets.upgrade ν C hC hT
      (VisitTerminalNativeAllDensityJets.idx hh _ (V0806FiniteInputLogJets.actual D.frame h
        hξ history j (h+1) (size D.p h) time D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ' hp))

#print axioms actual
#print axioms densities
end
end ColdStartV13.V0806ChronologicalRegularity

#assert_standard_axioms ColdStartV13.V0806ChronologicalRegularity.actual
#assert_standard_axioms ColdStartV13.V0806ChronologicalRegularity.densities
