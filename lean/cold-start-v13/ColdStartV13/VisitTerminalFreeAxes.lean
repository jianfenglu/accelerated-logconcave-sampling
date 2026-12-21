import ColdStartV13.VisitTerminalSpareRotation
import ColdStartV13.VisitTerminalPhysicalFrame
namespace ColdStartV13.VisitTerminalFreeAxes
open Real
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalSpareRotation ColdStartV13.VisitTerminalPhysicalFrame
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTerminalJointFactor
noncomputable section
variable {C E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ip" => inner ℝ
def inflate (D : C→L[ℝ]E) (S A : C) (X G : E) : C→L[ℝ]E :=
  D + (innerSL ℝ S).smulRight X+(innerSL ℝ A).smulRight G
theorem inflate_apply (D : C→L[ℝ]E) (S A z : C) (X G : E) :
    inflate D S A X G z=D z+(ip S z) • X+(ip A z) • G := rfl
theorem coefficients (D : C→L[ℝ]E) (S A : C) (X G₀ G : E) (p b : ℝ)
    (hS : ip S S=1) (hA : ip A A=1) (hSA : ip S A=0) (hDS : D S=0) (hDA : D A=0) :
    lift (inflate D S A X G₀) (b • S-A) p (b^2) G =
    inflate D S A (upperSpare p b X G₀ G) (upperLast p b X G₀ G) := by
  apply ContinuousLinearMap.ext; intro z
  have hAS : ip A S=0 := (real_inner_comm _ _).trans hSA
  simp only [VisitTerminalNoisyRow.lift_apply,inflate_apply,L,rank,inner_sub_left,
    real_inner_smul_left,hS,hA,hSA,hAS,map_add,map_smul,map_sub,hDS,hDA,
    upperSpare,upperLast,u,v,w,t]
  simp only [div_eq_mul_inv]
  module
theorem frame {k H : ℕ} :
    ip (fS k H) (fS k H)=1 ∧ ip (f0 k H) (f0 k H)=1 ∧ ip (fS k H) (f0 k H)=0 := by
  simp only [fS,f0,axis_pair]; simp
theorem physical_coefficients {k H : ℕ} (g j : ℝ) (D : Coeff k H→L[ℝ]E)
    (hDS : D (fS k H)=0) (hDA : D (f0 k H)=0) (X G₀ G : E) (p : ℝ) :
    let b := (spareSize k H g j)⁻¹
    lift (inflate D (fS k H) (f0 k H) X G₀) (ell k H g j) p (chi k H g j) G =
    inflate D (fS k H) (f0 k H) (upperSpare p b X G₀ G) (upperLast p b X G₀ G) := by
  intro b
  have h := frame (k:=k) (H:=H)
  simpa only [ell,chi,inv_pow,b] using coefficients D (fS k H) (f0 k H) X G₀ G p b h.1 h.2.1 h.2.2 hDS hDA
theorem attenuation {k H : ℕ} (hk : 1≤k) (g j : ℝ) {p : ℝ} (hp : 10≤p) :
    let b := (spareSize k H g j)⁻¹
    let sg := spareGain (actualDirection k H g j) (spareID k H) (gain p)
    r p b=sg ∧ b*t p=√(1-sg^2) := by
  intro b sg
  obtain ⟨hρ,hρ0,_⟩ := spareSize_budget hk H g j
  let ρ := spareSize k H g j
  have hρ' : 0<ρ := hρ
  have hχ := (coords (H:=H) hk g j).2.2.2.2.2.2.2
  have hb : b^2<p := by
    change ((spareSize k H g j)^2)⁻¹≤128/127 at hχ
    rw [←inv_pow] at hχ
    change (spareSize k H g j)⁻¹^2<p; linarith
  obtain ⟨⟨hT,hr,_,hR⟩,_⟩ := numeric hb
  have hp₀ : 0<p := by linarith
  have hD : 0<1+p := by linarith
  have ht : (t p)^2=(1+p)⁻¹ := by rw [t,inv_pow,sq_sqrt hD.le]
  have hG := gain_sq hp₀
  have hE : (r p b)^2*ρ^2=(gain p)^2-(1-ρ^2) := by
    rw [mul_pow,ht] at hR
    have hh : b^2*ρ^2=1 := by change ρ⁻¹^2*ρ^2=1; field_simp
    have hgg : (gain p)^2=1-(1+p)⁻¹ := by rw [hG]; field_simp; ring
    rw [hgg]
    linear_combination ρ^2*hR - (1+p)⁻¹*hh
  have hP : 0≤(gain p)^2-(1-ρ^2) := hE ▸ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have heq : r p b=sg := by
    change r p b=√((gain p)^2-(1-ρ^2))/ρ
    apply (eq_div_iff hρ'.ne').2
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt hP,hE]
  refine ⟨heq,?_⟩
  rw [←heq,show 1-(r p b)^2=(b*t p)^2 by linarith only [hR],sqrt_sq]
  exact mul_nonneg (inv_nonneg.2 hρ.le) hT.le
end
end ColdStartV13.VisitTerminalFreeAxes
#print axioms ColdStartV13.VisitTerminalFreeAxes.physical_coefficients
#print axioms ColdStartV13.VisitTerminalFreeAxes.attenuation
