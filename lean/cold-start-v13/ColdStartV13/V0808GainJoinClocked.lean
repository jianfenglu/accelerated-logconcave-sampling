import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Prod

/-! Remove the positive controller clock only after paying the two
literal signed summands on their genuine product law. This prepares
the exact unclocked derivative for FTC and keeps the paid clock in
the final error; there is no new high-side estimate. -/
namespace ColdStartV13.V0808GainJoinClocked
open MeasureTheory Filter
noncomputable section

theorem actual {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ρ : Measure Y) [SFinite ρ]
    {τ : ℝ} (hτ : 0<τ) (R K Q D : X×Y→ℝ)
    (iK : Integrable K (μ.prod ρ)) (iQ : Integrable Q (μ.prod ρ)) (iD : Integrable D (μ.prod ρ))
    (hr : ∀ᵐ z ∂μ.prod ρ,τ*(R z-K z)=Q z+D z) :
    let E := fun s=>∫p,τ⁻¹*(Q (s,p)+D (s,p)) ∂ρ
    Integrable R (μ.prod ρ) ∧ Integrable E μ ∧
      (∀ᵐ s ∂μ,(∫p,R (s,p) ∂ρ)=(∫p,K (s,p) ∂ρ)+E s) ∧
      τ*(∫s,|E s| ∂μ)≤(∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ) ∧
      τ*(∫z,|R z-K z| ∂μ.prod ρ)≤(∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ) := by
  intro E
  let S := fun z=>Q z+D z
  let U := fun z=>τ⁻¹*S z
  have iS : Integrable S (μ.prod ρ) := iQ.add iD
  have iU : Integrable U (μ.prod ρ) := iS.const_mul _
  have hR : (fun z=>K z+U z)=ᵐ[μ.prod ρ] R := hr.mono (fun z he=>by
    have h := congrArg (fun x : ℝ=>τ⁻¹*x) he
    rw [←mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul] at h
    change K z+τ⁻¹*(Q z+D z)=R z
    linarith only [h])
  have iR : Integrable R (μ.prod ρ) := (iK.add iU).congr hR
  have iE : Integrable E μ := iU.integral_prod_left
  have hE : (fun s=>∫p,R (s,p) ∂ρ)=ᵐ[μ] fun s=>(∫p,K (s,p) ∂ρ)+E s := by
    have he := Measure.ae_ae_of_ae_prod hR
    filter_upwards [he,iK.prod_right_ae,iU.prod_right_ae] with s hs hk hu
    change (∫p,R (s,p) ∂ρ)=(∫p,K (s,p) ∂ρ)+(∫p,U (s,p) ∂ρ)
    rw [←integral_add hk hu]
    have hs' : (fun p=>K (s,p)+U (s,p))=ᵐ[ρ] (fun p=>R (s,p)) := hs
    exact integral_congr_ae (Filter.EventuallyEq.symm hs')
  have hCap : (∫z,|S z| ∂μ.prod ρ)≤(∫z,|Q z| ∂μ.prod ρ)+(∫z,|D z| ∂μ.prod ρ) := by
    have h := integral_mono iS.abs (iQ.abs.add iD.abs) (fun z=>abs_add_le (Q z) (D z))
    exact h.trans_eq (integral_add iQ.abs iD.abs)
  have hScale (x : ℝ) : τ*|τ⁻¹*x|=|x| := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hτ.le),←mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul]
  refine ⟨iR,iE,hE,?_,?_⟩
  · rw [←integral_const_mul]
    have hEq : (fun s=>τ*|E s|)=fun s=>|∫p,S (s,p) ∂ρ| := by
      funext s
      change τ*|∫p,τ⁻¹*S (s,p) ∂ρ|=_
      rw [integral_const_mul,hScale]
    rw [hEq]
    calc
      _ ≤ ∫s,∫p,|S (s,p)| ∂ρ ∂μ :=
        integral_mono (iS.integral_prod_left.abs) (iS.abs.integral_prod_left)
          (fun _=>abs_integral_le_integral_abs)
      _ ≤ _ := by rw [←integral_prod _ iS.abs]; exact hCap
  · rw [←integral_const_mul]
    have he : (fun z=>τ*|R z-K z|)=ᵐ[μ.prod ρ] fun z=>|S z| := by
      filter_upwards [hR] with z hz
      change K z+U z=R z at hz
      rw [←hz,add_sub_cancel_left]
      exact hScale _
    rw [integral_congr_ae he]
    exact hCap

end
end ColdStartV13.V0808GainJoinClocked
#assert_standard_axioms ColdStartV13.V0808GainJoinClocked.actual
#print axioms ColdStartV13.V0808GainJoinClocked.actual
