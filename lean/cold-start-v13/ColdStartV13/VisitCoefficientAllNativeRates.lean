
import ColdStartV13.VisitCoefficientScheduledPortFinish
import ColdStartV13.VisitCoefficientNativeValueRows
import ColdStartV13.VisitCoefficientAnalyticAbsorption
namespace ColdStartV13.VisitCoefficientAllNativeRates
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.QuadratureError
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientNativeValueRows
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientNativePortPipeline
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitGaussianInitialMismatch
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem from_primitives (target:ℕ):
    ∃B:ℕ,∀{d:ℕ} (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool),
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let R:=C.q^2
    let ψ:=R^2/(C.L:ℝ)
    let Γ:=(stdGaussian (V (Fin d))).prod (stdGaussian (V (Fin d)))
    let δ:=((base C)⁻¹)^B
    ∀A φ Ψ,Genuine C r A φ Ψ →
      (∀x,∀s∈unit,∀v∈unit,∀c∈unit,
         MemLp (werr C r x (Ψ x) A s v c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A s v c)≤(3*r)*(C.L*δ)+((1/2:ℝ)/ψ)*(C.L*δ))→
      (∀x,∀s∈unit,∀c∈unit,
         MemLp (G C r x (Ψ x) A s c) 2 Γ ∧ rms Γ (G C r x (Ψ x) A s c)≤(1/2:ℝ)*(2*δ)+(2*r*ψ)*δ)→
      (∀x b,let D:=Raw C r x (Ψ x) A t true b term (φ x) (velocity C x hr.1 hr.2)
          MemLp D 2 Γ ∧ rms Γ D≤(if b then δ else (if term then 0 else r*C.L*δ)+((1/2:ℝ)/ψ)*C.L*δ))→
      ∀x,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑j,(gaussianE C u i a term .lag x w g j)^2) ∂stdGaussian (V (Fin d)) ∂stdGaussian (V (Fin d)))≤
        ENNReal.ofReal ((base C)⁻¹^target) ∧
      VisitCoefficientLocalVelocityPrice.fibre C u i a term x≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨B,H⟩:=VisitCoefficientScheduledPortFinish.actual target
  refine ⟨B+8,?_⟩
  intro d C u i a term hr r t R ψ Γ δ A φ Ψ HG HW HGs HD
  let e:=(base C)⁻¹^B
  have δ0:0≤δ:=pow_nonneg (inv_nonneg.mpr (show 0≤base C by unfold base;positivity)) _
  have huD:δ≤e:=by
    have hd:1≤base C:=by unfold base;exact one_le_pow₀ (by norm_num)
    apply pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)
    omega
  obtain ⟨hW,hG,_⟩:=VisitCoefficientAnalyticAbsorption.actual C i a B δ δ δ0 δ0 le_rfl le_rfl
  change (3*r)*(C.L:ℝ)*δ+((1/2:ℝ)/ψ)*(C.L:ℝ)*δ≤e at hW
  change 2*((1/2:ℝ)+r*ψ)*δ≤e at hG
  have hW' : (3*r)*(C.L*δ)+((1/2:ℝ)/ψ)*(C.L*δ)≤e:=by nlinarith only [hW]
  have hG' : (1/2:ℝ)*(2*δ)+(2*r*ψ)*δ≤e:=by nlinarith only [hG]
  have ht:t∈unit:=(u i a).property
  have hc:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hv(term:Bool):(if term then (1:ℝ) else 0)∈unit:=by cases term <;> norm_num [unit]
  apply H C u i a term A φ Ψ HG
  · intro x j
    have h:=HW x _ (node_mem_unitInterval ((2^C.p)^2) j.1) _ (node_mem_unitInterval (2^C.p) j.2.1) _ (node_mem_unitInterval (2^C.p) j.2.2)
    exact ⟨h.1,h.2.trans hW'⟩
  · intro x j
    rw [gerr_eq]
    have h:=HGs x _ (node_mem_unitInterval ((2^C.p)^2) j.1) _ (node_mem_unitInterval (2^C.p) j.2.2)
    exact ⟨h.1,h.2.trans hG'⟩
  · intro x dot b
    cases dot
    · rw [VisitCoefficientNativeValueRows.value C x (Ψ x) A (φ x) (HG.2.2.1 x) HG.1]
      cases b
      · have h:=HW x t ht _ (hv term) (1/2) hc
        exact ⟨h.1,h.2.trans hW'⟩
      · have h:=HGs x t ht (1/2) hc
        exact ⟨h.1,h.2.trans hG'⟩
    · refine ⟨(HD x b).1,(HD x b).2.trans ?_⟩
      cases b
      · have non:0≤r*C.L*δ:=mul_nonneg (mul_nonneg hr.1.le (Nat.cast_nonneg _)) δ0
        have hh:(if term then (0:ℝ) else r*C.L*δ)≤r*C.L*δ:=by cases term; exact le_rfl; exact non
        change (if term then (0:ℝ) else r*C.L*δ)+((1/2:ℝ)/ψ)*C.L*δ≤e
        calc _≤r*C.L*δ+((1/2:ℝ)/ψ)*C.L*δ:=add_le_add hh le_rfl
          _≤e:=by nlinarith only [hW,non]
      · exact huD
end
end ColdStartV13.VisitCoefficientAllNativeRates
#print axioms ColdStartV13.VisitCoefficientAllNativeRates.from_primitives

