import ColdStartV13.VisitInitialEntropyRawProductMeas
import ColdStartV13.VisitImpulseNativeObservableBorel
import ColdStartV13.VisitTerminalPhysicalPath

namespace ColdStartV13.VisitInitialEntropyProductParams
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitInitialEntropyLagPrice ColdStartV13.VisitInitialEntropyCompactLag
open ColdStartV13.VisitInitialEntropyCompactColumn ColdStartV13.VisitInitialEntropyOriginalFibre
open ColdStartV13.VisitCoefficientInitialNativeLag
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

abbrev Param (d : ℕ) := (ℝ×Space d)×ℝ
def x (u : Param d) := u.1.2
def p (u : Param d) := max 10 u.2
def s (u : Param d) := clip (1/16) u.1.1
def β (u : Param d) := gain (p u)
def e (C : Data d) (ζ : Reduction C.p C.H) (u : Param d) :=
  full (β u) (retained C.p C.H ζ (s u))

/-- The exact physical compact-column parameter source. -/
theorem parameters (C : Data d) (ζ : Reduction C.p C.H) :
    Measurable (x (d:=d)) ∧ Measurable (p (d:=d)) ∧ Measurable (s (d:=d)) ∧
      Measurable (β (d:=d)) ∧ (∀q : Param d,0<β q) ∧ (∀q : Param d,(β q)^2<1) ∧
      (∀j : Fin (Total C.p C.H+1),Measurable (fun q=>e C ζ q j)) ∧
      (∀q : Param d,mass (e C ζ q)=(β q)^2) := by
  let A := Param d
  have hx : Measurable (x (d:=d)) := measurable_fst.snd
  have hp : Measurable (p (d:=d)) := measurable_const.max measurable_snd
  have hs : Measurable (s (d:=d)) := (clip_meas _).comp measurable_fst.fst
  have hβ : Measurable (β (d:=d)) := by
    unfold β gain p
    fun_prop
  have hp₀ (q : A) : 10≤p q := le_max_left _ _
  have hb₀ (q : A) : 0<β q := (VisitCoefficientActiveBudget.physical_gain (hp₀ q)).1
  have hb₁ (q : A) : (β q)^2<1 := (VisitCoefficientActiveBudget.physical_gain (hp₀ q)).2.2
  have hE (q : A) : mass (e C ζ q)=(β q)^2 := by
    apply fixed_norm
    have hh : s q∈Icc (0:ℝ) (1/16) := clip_mem (show (0:ℝ)≤1/16 by norm_num) q.1.1
    calc
      _ ≤ (s q)^2*2 := retained_mass C.p1 ζ _
      _ ≤ 1/2 := by nlinarith [hh.1,hh.2,mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
      _ ≤ _ := VisitTerminalPhysicalPath.bound (hp₀ q)
  have ha (j : Fin (Total C.p C.H)) : Measurable (fun q : A=>retained C.p C.H ζ (s q) j) :=
    hs.mul_const _
  have he (j : Fin (Total C.p C.H+1)) : Measurable (fun q : A=>e C ζ q j) := by
    induction j using Fin.lastCases with
    | cast j => simpa only [e,full,Fin.lastCases_castSucc] using ha j
    | last =>
      simp only [e,full,Fin.lastCases_last]
      exact (hβ.pow_const 2 |>.sub (Finset.measurable_sum _ (fun i _=>(ha i).pow_const 2))).sqrt
  exact ⟨hx,hp,hs,hβ,hb₀,hb₁,he,hE⟩

/-- The original compact marked product, before any parameter integration. -/
theorem body_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (ζ : Reduction C.p C.H) (x : ℝ × X)
    {p : ℝ} (hp : 10≤p) (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (y : ArraySpace (Total C.p C.H+1) d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ x.1)
    let r := (0:Fin (Total C.p C.H)).castSucc
    ENNReal.ofReal |∑ i : Fin d,
      VisitCoefficientMaterialAdjoint.residual μ β e
        (VisitCoefficientInitialNativePrice.bareScore C t x.2 (true,i))
        (VisitCoefficientInitialEndpoint.scoreN C t x.2 (true,i)) y *
      VisitCoefficientMaterialAdjoint.residual μ β e
        (VisitCoefficientInitialNativePrice.bareDelta C t x.2 i) (fun _=>0) y|=
    slotProduct C t x.2 x.1 θ (readBlock r y) (z μ β (normalizedRead β e y)) := by
  intro β e r
  let I := Function.Embedding.refl (Fin (Total C.p C.H+1))
  have hI : ∀a,a∉univ.map I→full (gain p) (retained C.p C.H ζ x.1) a=0 := by
    intro a ha'
    exact False.elim (ha' (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  have hkeep : keep I y=y := by ext i; rfl
  have hh := factor C ht μ x.2 ζ x.1 hp I r rfl hI θ hθ y
  dsimp only at hh
  change _=compactProduct C t μ x.2 β (e r) e r θ (keep I y) at hh
  rw [hkeep,show e r=x.1 from length_root C.H ζ β x.1] at hh
  exact hh


#print axioms parameters
#print axioms body_eq
end
end ColdStartV13.VisitInitialEntropyProductParams
