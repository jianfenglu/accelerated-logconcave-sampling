import ColdStartV13.V13SignedAngularFieldOperatorBundle
import ColdStartV13.V13SignedAngularGeometrySecondBundle

section
-- Module fragment fixed_leaves (moved here: no terminal dependency)
open Set Filter
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularAtomTape ColdStartV13.SignedAngularGainAtoms
open ColdStartV13.SignedAngularPhysicalGradTape
open ColdStartV13.SignedAngularSmoothTapeRing ColdStartV13.SignedAngularLocalizedAtoms
open ColdStartV13.SignedAngularIterateRead ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularChart
namespace ColdStartV13.SignedAngularFixedLeaves
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "Op"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,Op)
local notation "P"=>ColdStartV13.SignedAngularPathAlgebra.Tape ι

section Generic
variable {F R:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing R] [NormedAlgebra ℝ R] {Ω:Set (ℝ×F)}

theorem affine_iterated (f:ℝ→R) (v:R) (h:∀z:ℝ,HasDerivAt f v z)
    (k:ℕ) (z:ℝ):
    iteratedDeriv k f z=if k=0 then f z else if k=1 then v else 0:=by
  cases k with
  | zero=>rfl
  | succ k=>
    rw [iteratedDeriv_succ',show deriv f=(fun _=>v) from funext (fun z=>(h z).deriv),
      iteratedDeriv_const]
    cases k <;> simp

theorem iterated_id_read (hΩ:IsOpen Ω) (f:field (R:=R) Ω) (k:ℕ)
    (z:ℝ) (x:F) (hz:(z,x)∈Ω):
    ((iterate (D hΩ (1,0)) k f : field (R:=R) Ω) (z,x)) =
       iteratedDeriv k (fun t=>f (t,x)) z:=by
  simpa only [ContinuousLinearMap.id_apply] using
    iterated_read hΩ (ContinuousLinearMap.id ℝ R) f k z x hz

theorem generic_constant_iterated (hΩ:IsOpen Ω) (M:R) (k:ℕ):
    iterate (D hΩ (1,0)) k (timeConstant (S:=Ω) M)=
      if k=0 then timeConstant (S:=Ω) M else timeConstant (S:=Ω) (0:R):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change D hΩ (1,0) (iterate (D hΩ (1,0)) k (timeConstant (S:=Ω) M))=_
    rw [ih]
    simp only [Nat.succ_ne_zero,ite_false]
    split <;> exact D_time_constant hΩ _

end Generic

omit [DecidableEq ι] in
theorem gain_smooth (t ψ:ℝ):ContDiff ℝ ∞ (gainTape (ι:=ι) t ψ):=by
  unfold gainTape signedAngle
  fun_prop

def gainField {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (t ψ:ℝ):(ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain):=
  localized (R:=P) hS (fun p=>gainTape (ι:=ι) t ψ p.1) (((gain_smooth (ι:=ι) t ψ).comp contDiff_fst).contDiffOn)

omit [DecidableEq ι] in
theorem gain_tape_iterated (t ψ z:ℝ) (k:ℕ):
    iteratedDeriv k (gainTape (ι:=ι) t ψ) z=
      if k=0 then gainTape t ψ z else if k=1 then gainTapeDeriv ψ else 0:=
  affine_iterated (R:=P) (gainTape (ι:=ι) t ψ) (gainTapeDeriv (ι:=ι) ψ)
    (gain_tape_deriv (ι:=ι) t ψ) k z

omit [DecidableEq ι] in
theorem gain_field_read {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (t ψ z:ℝ) (x:X) (hz:(z,x)∈chartDomain) (k:ℕ):
    (iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) k (gainField hS t ψ)) (z,x)=
      if k=0 then gainTape t ψ z else if k=1 then gainTapeDeriv ψ else 0:=by
  have H:=iterated_id_read (R:=P) hS (gainField hS t ψ) k z x hz
  have hc:ContinuousAt (fun t:ℝ=>(t,x)) z:=continuousAt_id.prodMk continuousAt_const
  have hE:(fun s=>gainField hS t ψ (s,x))=ᶠ[𝓝 z]gainTape (ι:=ι) t ψ:=
    (hc.eventually (hS.mem_nhds hz)).mono (fun s hs=>by
      change zeroOutside chartDomain (fun p=>gainTape (ι:=ι) t ψ p.1) (s,x)=_
      change (s,x)∈chartDomain at hs
      exact ite_eq_left hs)
  rw [hE.iteratedDeriv_eq k,gain_tape_iterated] at H
  exact H

omit [DecidableEq ι] in
theorem constant_iterated {chartDomain : Set (ℝ × ColdStartV13.GaussianSobolev.V (Option Bool × ι))}  (hS:IsOpen chartDomain) (M:P) (k:ℕ):
    iterate (R:=ColdStartV13.SignedAngularPathAlgebra.FieldCarrier ι chartDomain) (D (R:=P) hS ((1:ℝ),(0:X))) k
      (timeConstant (R:=P) (S:=chartDomain) M)=
      if k=0 then timeConstant (R:=P) (S:=chartDomain) M
      else timeConstant (R:=P) (S:=chartDomain) (0:P):=
  generic_constant_iterated (R:=P) hS M k

omit [DecidableEq ι] in
theorem gain_norm (t ψ z:ℝ) (ht:|t|≤1) (hz:|signedAngle ψ z|≤1) (hψ:|ψ|≤1)
    (k:ℕ) (b:Bool) (u:UnitInterval):
    ‖EAt b u (if k=0 then gainTape (ι:=ι) t ψ z else if k=1 then gainTapeDeriv ψ else 0)‖≤4:=by
  have hH:‖(gainH:Op)‖≤1:=by simpa [gainH] using (padded_gain_norm 1 0)
  have hV:‖(gainV:Op)‖≤1:=by simpa [gainV] using (padded_gain_norm 0 1)
  by_cases h0:k=0
  · subst k
    cases b
    · change ‖(2*signedAngle ψ z) • (gainV:Op)‖≤4
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:=mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num:0≤(2:ℝ))) hV (norm_nonneg _) (by norm_num:0≤(2*1:ℝ))
      norm_num at HH; exact HH.trans (by norm_num)
    · change ‖(2*t) • (gainH:Op)‖≤4
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have HH:=mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num:0≤(2:ℝ))) hH (norm_nonneg _) (by norm_num:0≤(2*1:ℝ))
      norm_num at HH; exact HH.trans (by norm_num)
  · by_cases h1:k=1
    · subst k
      cases b
      · change ‖(-2*ψ) • (gainV:Op)‖≤4
        rw [norm_smul,Real.norm_eq_abs,abs_mul,show |(-2:ℝ)|=2 by norm_num]
        have HH:=mul_le_mul (mul_le_mul_of_nonneg_left hψ (by norm_num:0≤(2:ℝ))) hV (norm_nonneg _) (by norm_num:0≤(2*1:ℝ))
        norm_num at HH; exact HH.trans (by norm_num)
      · change ‖(0:Op)‖≤4
        norm_num
    · rw [ite_eq_right h0,ite_eq_right h1]
      cases b <;> change ‖(0:Op)‖≤4 <;> norm_num

end
end ColdStartV13.SignedAngularFixedLeaves
#print axioms ColdStartV13.SignedAngularFixedLeaves.gain_field_read
#print axioms ColdStartV13.SignedAngularFixedLeaves.gain_norm

end
#print axioms ColdStartV13.SignedAngularFixedLeaves.gain_smooth
#print axioms ColdStartV13.SignedAngularFixedLeaves.gain_tape_iterated
#print axioms ColdStartV13.SignedAngularFixedLeaves.constant_iterated
