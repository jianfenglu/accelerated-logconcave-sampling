import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitImpulseLocalRawMoments
import ColdStartV13.VisitTerminalBorelSource
import ColdStartV13.ClockScheduledHstarPrice
import Mathlib.Probability.Kernel.WithDensity

/-! Exact native half-clock parameters and the raw retained-array kernel, isolated
from unrelated entropy product statements. The input is the original history law. -/
namespace ColdStartV13.V0808DirectNativeKernel
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ParametricRetainedLikelihood
open scoped ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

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

theorem joint (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hb₀ : ∀t,0<β t) (hb₁ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j)) (hlen : ∀t,(∑j,e t j^2)=(β t)^2) :
    ∃ J : Kernel T Y, IsMarkovKernel J ∧
      ∀ t,J t=(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst := by
  let R := fun q : T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR : Measurable R := read_joint β hb e he
  let D := fun t (y : Y)=>ENNReal.ofReal (Real.exp (ell (K t) (β t) (R (t,y))))
  have hD : Measurable (Function.uncurry D) :=
    (((parametric_ell_measurable K hb).comp (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  let J := (Kernel.const T (stdGaussian Y)).withDensity D
  have hEq (t : T) : J t=(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst := by
    calc
      J t = (stdGaussian Y).withDensity (D t) := by
        change ((Kernel.const T (stdGaussian Y)).withDensity D) t=_
        rw [Kernel.withDensity_apply _ hD,Kernel.const_apply]
      _ = _ := (law_density (K t) (hb₀ t) (hb₁ t) (e t) (hlen t)).symm
  refine ⟨J,⟨fun t=>?_⟩,hEq⟩
  rw [hEq t]
  exact VisitImpulseLocalRawMoments.probability (K t) (β t) (e t)

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    ∃ J : Kernel (Param d) (ArraySpace (Total C.p C.H+1) d), IsMarkovKernel J ∧
      ∀ t,J t=(sourceRetainedJoint (Λ.condKernel (x t)) (axis (β t) (e C ζ t)) (β t)).fst := by
  obtain ⟨hx,_,_,hb,hb₀,hb₁,he,hLen⟩ := parameters C ζ
  let K := Λ.condKernel.comap (x (d:=d)) hx
  obtain ⟨J,hJ,hEq⟩ := joint K β hb hb₀ hb₁ (e C ζ) he hLen
  refine ⟨J,hJ,fun t=>?_⟩
  simpa only [K,Kernel.comap_apply] using hEq t

end
end ColdStartV13.V0808DirectNativeKernel

#assert_standard_axioms ColdStartV13.V0808DirectNativeKernel.parameters
#print axioms ColdStartV13.V0808DirectNativeKernel.parameters
#assert_standard_axioms ColdStartV13.V0808DirectNativeKernel.joint
#print axioms ColdStartV13.V0808DirectNativeKernel.joint
#assert_standard_axioms ColdStartV13.V0808DirectNativeKernel.actual
#print axioms ColdStartV13.V0808DirectNativeKernel.actual
