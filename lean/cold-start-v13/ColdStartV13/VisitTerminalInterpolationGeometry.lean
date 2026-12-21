import ColdStartV13.VisitInterpolatedMomentumLaw
import ColdStartV13.VisitSparePhysical

/-! Actual terminal interpolation axes. The additional position noise
axis is essential: l is f_S/ρ−f₀, not just f_S/ρ, so |e−l|²=ρ⁻². -/
namespace ColdStartV13.VisitTerminalInterpolationGeometry
open Real InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianDirection ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitInterpolatedMomentumLaw
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Geometry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  fS : E
  f0 : E
  fX : E
  eUnit : ⟪e,e⟫ = 1
  sUnit : ⟪fS,fS⟫ = 1
  zUnit : ⟪f0,f0⟫ = 1
  xUnit : ⟪fX,fX⟫ = 1
  noZero : ⟪e,f0⟫ = 0
  spareZero : ⟪fS,f0⟫ = 0
  spareInit : ⟪fS,fX⟫ = 0
  zeroInit : ⟪f0,fX⟫ = 0
  sparePos : 0 < ⟪e,fS⟫
  spareBound : 127/128 ≤ ⟪e,fS⟫^2

def ρ (g : Geometry E) : ℝ := ⟪g.e,g.fS⟫
def s (g : Geometry E) : ℝ := ⟪g.e,g.fX⟫
def ell (g : Geometry E) : E := (ρ g)⁻¹ • g.fS-g.f0
def n (g : Geometry E) : E := s g • (g.e+g.f0)-g.fX
def d0 (g : Geometry E) : E := g.e-ell g
def chi (g : Geometry E) : ℝ := ⟪d0 g,d0 g⟫

theorem e_ell (g : Geometry E) : ⟪g.e,ell g⟫ = 1 := by
  unfold ell
  rw [inner_sub_right,real_inner_smul_right,g.noZero,sub_zero]
  exact inv_mul_cancel₀ g.sparePos.ne'

theorem ell_ell (g : Geometry E) : ⟪ell g,ell g⟫ = (ρ g)⁻¹^2+1 := by
  have hz : ⟪g.f0,g.fS⟫ = 0 := (real_inner_comm _ _).trans g.spareZero
  simp only [ell,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    g.spareZero,hz,g.sUnit,g.zUnit]
  ring

theorem e_n (g : Geometry E) : ⟪g.e,n g⟫ = 0 := by
  simp only [n,inner_sub_right,real_inner_smul_right,inner_add_right,g.eUnit,g.noZero,s]
  ring

theorem n_n (g : Geometry E) : ⟪n g,n g⟫ = 1 := by
  have he0 : ⟪g.f0,g.e⟫ = 0 := (real_inner_comm _ _).trans g.noZero
  have hx0 : ⟪g.fX,g.f0⟫ = 0 := (real_inner_comm _ _).trans g.zeroInit
  have hxe : ⟪g.fX,g.e⟫ = s g := real_inner_comm _ _
  simp only [n,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,g.eUnit,g.noZero,he0,g.zUnit,g.xUnit,g.zeroInit,hx0,hxe]
  unfold s
  ring

theorem ell_n (g : Geometry E) : ⟪ell g,n g⟫ = 0 := by
  have he : ⟪ell g,g.e⟫ = 1 := (real_inner_comm _ _).trans (e_ell g)
  have h0 : ⟪ell g,g.f0⟫ = -1 := by
    simp only [ell,inner_sub_left,real_inner_smul_left,g.spareZero,g.zUnit,mul_zero,zero_sub]
  have hx : ⟪ell g,g.fX⟫ = 0 := by
    simp only [ell,inner_sub_left,real_inner_smul_left,g.spareInit,g.zeroInit,mul_zero,sub_zero]
  simp only [n,inner_sub_right,real_inner_smul_right,inner_add_right,he,h0,hx]
  ring

theorem chi_eq_and_bounds (g : Geometry E) :
    chi g = ((ρ g)^2)⁻¹ ∧ 0 ≤ chi g ∧ chi g ≤ 128/127 := by
  have he : ⟪ell g,g.e⟫ = 1 := (real_inner_comm _ _).trans (e_ell g)
  have hχ : chi g = ((ρ g)^2)⁻¹ := by
    simp only [chi,d0,inner_sub_left,inner_sub_right,g.eUnit,e_ell,he,ell_ell,inv_pow]
    ring
  refine ⟨hχ,real_inner_self_nonneg,?_⟩
  rw [hχ]
  exact (inv_anti₀ (by norm_num : 0 < (127:ℝ)/128) g.spareBound).trans_eq (by norm_num)

theorem interpolated_direction_norm (g : Geometry E) (h : ℝ) :
    ⟪g.e+h • d0 g,g.e+h • d0 g⟫ = 1+chi g*h^2 ∧
      ⟪g.e+h • d0 g,n g⟫ = 0 := by
  have hd : ⟪g.e,d0 g⟫ = 0 := by rw [d0,inner_sub_right,g.eUnit,e_ell,sub_self]
  have hde : ⟪d0 g,g.e⟫ = 0 := (real_inner_comm _ _).trans hd
  have hdn : ⟪d0 g,n g⟫ = 0 := by rw [d0,inner_sub_left,e_n,ell_n,sub_self]
  constructor
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      g.eUnit,hd,hde,chi]
    ring
  · rw [inner_add_left,real_inner_smul_left,e_n,hdn,mul_zero,add_zero]

def terminalRead {I : Type*} [Fintype I] (g : Geometry E) (B : E →L[ℝ] EuclideanSpace ℝ I)
    (p h : ℝ) (G : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  interpolatedRow (chi g) h p (B (g.e+h • d0 g),G)

theorem terminalRead_zero {I : Type*} [Fintype I] (g : Geometry E) (B : E →L[ℝ] EuclideanSpace ℝ I)
    {p : ℝ} (hp : 10 ≤ p) (G : EuclideanSpace ℝ I) :
    terminalRead g B p 0 G = precisionGain p • B g.e+√(1-(precisionGain p)^2) • G := by
  have hp₀ : 0 < p := by linarith
  have hD : 0 < 1+p := by linarith
  unfold terminalRead interpolatedRow precisionGain
  simp only [zero_smul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,
    smul_add, smul_smul]
  rw [←sqrt_mul (by positivity : 0 ≤ p/(1+p)),sq_sqrt (by positivity : 0 ≤ p/(1+p))]
  have he : p/(1+p)*(1/p) = 1-p/(1+p) := by field_simp; ring
  rw [he]

end
end ColdStartV13.VisitTerminalInterpolationGeometry
open ColdStartV13.VisitTerminalInterpolationGeometry
#print axioms chi_eq_and_bounds
#print axioms interpolated_direction_norm
#print axioms terminalRead_zero
