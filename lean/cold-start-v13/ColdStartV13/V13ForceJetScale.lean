import ColdStartV13.ImplicitRowPhysicalScale

/-! Conversion of the checked normalized physical force coefficients
to the Sobolev spatial scale `ρ^j D^{j+1}Q/(ar)`. -/
namespace ColdStartV13.V13ForceJetScale

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowPhysicalScale

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factor rρ in the physical readout exactly cancels all but
the factorial/geometric part of the source Sobolev normalization.
No Euclidean dimension enters this transfer. -/
theorem force_jet_sobolev_scale (Q : V ι→V ι) (x : V ι) {a r ρ : ℝ}
    (ha : 0<a) (hr : 0<r) (hρ : 0<ρ) (j : ℕ)
    (hs : allSplits (coeffTensor (jet Q x (j+1))) (a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1)))
    (ht : allTests (coeffTensor (jet Q x (j+1))) (fun _ w=>Real.sqrt (energy w))
      (a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1))) :
    let J := (ρ^j/(a*r)) • iteratedFDeriv ℝ (j+1) Q x
    let C := (32:ℝ)^(j+1)*((j+1).factorial:ℝ)
    allSplits (coeffTensor J) C ∧ allTests (coeffTensor J) (fun _ w=>Real.sqrt (energy w)) C := by
  intro J C
  let b : ℝ := (ρ^j/(a*r))*((j+1).factorial:ℝ)
  have hb : 0≤b := by unfold b; positivity
  have hn : (0:ℝ)<((j+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (j+1)
  have he : J=b • jet Q x (j+1) := by
    dsimp [J,b,jet]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
  have hC : b*(a*(32*r)^(j+1)*(r*ρ)/(r*ρ)^(j+1))=C := by
    dsimp [b,C]
    rw [show (32*r:ℝ)^(j+1)=(32:ℝ)^(j+1)*r^(j+1) by rw [mul_pow]]
    rw [mul_pow r ρ, pow_succ ρ]
    field_simp
  rw [he,coeffTensor_smul,← hC]
  exact scaled_controls hs ht hb

end
end ColdStartV13.V13ForceJetScale
