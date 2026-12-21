
import ColdStartV13.VisitCoefficientGaussianResidualPrice
import ColdStartV13.VisitCoefficientDerivativeFixture
import ColdStartV13.VisitCoefficientAllClockRows
namespace ColdStartV13.VisitCoefficientResidualTwoPorts
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.VisitGrid
open ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitFreshPhysicalVelocity
open ColdStartV13.VisitCoefficientDerivativeFixture ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientAllClockRows
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def posErr (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (t:ℝ)
    (φ:E≃E) (Ψ:ℝ→Z→Z) (z:Z):E:=
  native C.frame hr hr1 x t false false true z-φ (Ψ t z).1

def spareErr (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (t:ℝ)
    (φ:E≃E) (Ψ:ℝ→Z→Z) (z:Z):E:=
  native C.frame hr hr1 x t true true true z-(1/2:ℝ) • H C r x φ (Ψ t z).1

theorem spare_exact (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (t:ℝ)
    (φ:E≃E) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z):
    spareErr C hr hr1 x t φ Ψ=
      (fun z=>native C.frame hr hr1 x t true true true z-observe φ Ψ (vec C r A x φ) t true true true z):=by
  funext z
  have hm : (fderiv ℝ (Prod.snd:Z→E) (Ψ t z))=ContinuousLinearMap.snd ℝ E E:=fderiv_snd
  unfold spareErr observe
  simp only [ite_true]
  change _ - _ = _ - (fderiv ℝ (Prod.snd:Z→E) (Ψ t z)) (vec C r A x φ (Ψ t z))
  exact congrArg (fun L:Z→L[ℝ]E=>native C.frame hr hr1 x t true true true z-L (vec C r A x φ (Ψ t z))) hm.symm

theorem paid (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H)
    (term:Bool) (x:E) (φ:E≃E) (Ψ:ℝ→Z→Z) (e₁ e₂:ℝ):
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let dc:=posErr C hr.1 hr.2 x t φ Ψ
    let dg:=spareErr C hr.1 hr.2 x t φ Ψ
    (MemLp dc 2 Γ ∧ rms Γ dc≤e₁)→(MemLp dg 2 Γ ∧ rms Γ dg≤e₂)→
    VisitCoefficientLocalZeroResidual.fibre C u i a term x≤ENNReal.ofReal (2*((1/2:ℝ)*C.a)^2*e₁^2+2*e₂^2) :=by
  intro hr t Γ dc dg hc hg
  let r:=radius C.q i.val (List.ofFn a.2)
  have h90:90≤C.A:=by have:=C.hA;omega
  have ht: t∈Icc (0:ℝ) 1:=(u i a).property
  obtain ⟨hs,hs1,_,_,_,_,_⟩:=geo C
  let Cf:=clock false true C.frame hr.1 hr.2 x t
  let dG:=fun z=>deriv (fun v=>clock true true C.frame hr.1 hr.2 x v z) t
  let Cr:=fun z=>φ (Ψ t z).1
  have hmC:Measurable Cf:=(rows h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode false true x ht).1.continuous.measurable
  have hmG:Measurable dG:=(rows h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode true true x ht).2.1.continuous.measurable
  have hn:=VisitFreshPhysicalVelocity.local_residual C.hk C.pars.1 hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
    hs.le hs1 (show 0≤(1/2:ℝ) by norm_num) x Cf Cr dG hmC hmG hc.1 hg.1
  let Rloc:=fun z:Z=>LocalResidualNodes.localResidual C.frame hr.1 hr.2 t (x,z)
  have eqR: Rloc=(fun z=> (1/2:ℝ) • H C r x (Equiv.refl E) (Cf z)-dG z) :=by
    funext z;exact VisitCoefficientLocalZeroResidual.physical_read C hr.1 hr.2 x t z
  have Hn:MemLp Rloc 2 Γ ∧ (∫z,‖Rloc z‖^2 ∂Γ)≤
    2*((1/2:ℝ)*C.a)^2*(∫z,‖dc z‖^2 ∂Γ)+2*(∫z,‖dg z‖^2 ∂Γ):=by
    rw [eqR];exact hn
  have hC:=VisitCoefficientGaussianResidualPrice.rms_sq Γ dc hc.1
  have hG:=VisitCoefficientGaussianResidualPrice.rms_sq Γ dg hg.1
  rw [hC,hG] at Hn
  have hb:(∫z,‖Rloc z‖^2 ∂Γ)≤2*((1/2:ℝ)*C.a)^2*e₁^2+2*e₂^2:=
    Hn.2.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hc.2 _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hg.2 _) (by norm_num)))
  have hI:Integrable (fun z=>‖Rloc z‖^2) Γ:=Hn.1.integrable_norm_pow (p:=2) (by norm_num)
  unfold VisitCoefficientLocalZeroResidual.fibre
  simp_rw [VisitCoefficientLocalZeroResidual.energy_read]
  change (∫⁻w,∫⁻g,ENNReal.ofReal (‖Rloc (w,g)‖^2) ∂stdGaussian E ∂stdGaussian E)≤_
  rw [←lintegral_prod (fun z=>ENNReal.ofReal (‖Rloc z‖^2)) hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hb
end
end ColdStartV13.VisitCoefficientResidualTwoPorts
#print axioms ColdStartV13.VisitCoefficientResidualTwoPorts.spare_exact
#print axioms ColdStartV13.VisitCoefficientResidualTwoPorts.paid

