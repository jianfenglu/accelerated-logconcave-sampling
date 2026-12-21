import ColdStartV13.VisitGaussianNativePostfitChild

open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients ColdStartV13.GainAngleRead ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientNativeValueRows
namespace ColdStartV13.VisitGaussianPostfitThetaReader
noncomputable section
variable {d p:ℕ} {q L r:ℝ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The literal original two observation coordinates, on the solved force
array; this is Θ itself and not the affine center x+r gᵀ Θ. -/
def fitW (F:Frame p q L E) (hr:0<r) (hr1:r≤1) (x:E) (u v c:ℝ) (z:Z):E:=
  z.1+∑j,thetaW p r (1/2) (q^2) L u v c j • actualForce F hr hr1 (x,z) j

def fitG (F:Frame p q L E) (hr:0<r) (hr1:r≤1) (x:E) (u c:ℝ) (z:Z):E:=
  z.2+∑j,thetaG p r (1/2) (q^2) L u c j • actualForce F hr hr1 (x,z) j

theorem renderW {Y:Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:Frame p q L E) (R:Reads p Y E) (i:Clock p) (path:List (Clock p)) (xy:E×Y) (u v c:ℝ):
    let a:=inputs F R i path xy
    let h:=radius_bounds F.q_pos F.q_ceil i path
    render F R (.localW i path u v c) xy=fitW F h.1 h.2 a.1 u v c a.2:=rfl

theorem renderG {Y:Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:Frame p q L E) (R:Reads p Y E) (i:Clock p) (path:List (Clock p)) (xy:E×Y) (u c:ℝ):
    let a:=inputs F R i path xy
    let h:=radius_bounds F.q_pos F.q_ceil i path
    render F R (.localG i path u c) xy=fitG F h.1 h.2 a.1 u c a.2:=rfl

theorem from_source (F:Frame p q L E) (hr:0<r) (hr1:r≤1) (x:E)
    (μ:Measure Z) (w:Cube p→ℝ) (D ref:Z→E) (Q:Cube p→Z→E) (eRaw eForce:ℝ):
    let Eraw:=fun z=>D z+(∑j,w j • Q j z)-ref z
    let Efit:=fun z=>D z+(∑j,w j • actualForce F hr hr1 (x,z) j)-ref z
    let δQ:=fun j z=>actualForce F hr hr1 (x,z) j-Q j z
    (MemLp Eraw 2 μ ∧ rms μ Eraw≤eRaw) →
    (∀j,MemLp (δQ j) 2 μ ∧ rms μ (δQ j)≤eForce) →
    MemLp Efit 2 μ ∧ rms μ Efit≤eRaw+(∑j,|w j|)*eForce:=by
  intro Eraw Efit δQ Hraw Hforce
  have e(z:Z):Efit z=Eraw z+∑j,w j • δQ j z:=by
    dsimp only [Efit,Eraw,δQ]
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    abel
  have hm:=mem_linear μ w δQ Eraw Efit (fun j=>(Hforce j).1) Hraw.1 e
  refine ⟨hm,(linear_error μ w δQ (fun j=>(Hforce j).1) Eraw Efit Hraw.1 hm e).trans ?_⟩
  apply add_le_add Hraw.2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (Hforce j).2 (abs_nonneg _)

/-- Both exact postfit observation reads from the same sampled physical
force array and actual orbit. No residual or comparison at a new seed. -/
theorem reads (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (u v c:ℝ) (eW eG eF:ℝ):
    let y:=Ψ u
    let ΘW:=fun z=>orderedRead A r x (y z).1 (y z).2 (time C.p (C.q^2) v) (tilt (C.q^2) C.L c)
    let ΘG:=fun z=>A (tilt (C.q^2) C.L c) 0 x (y z).2
    let dW:=fun z=>fitW C.frame hr hr1 x u v c z-ΘW z
    let dG:=fun z=>fitG C.frame hr hr1 x u c z-ΘG z
    (MemLp (werr C r x Ψ A u v c) 2 Γ ∧ rms Γ (werr C r x Ψ A u v c)≤eW) →
    (MemLp (G C r x Ψ A u c) 2 Γ ∧ rms Γ (G C r x Ψ A u c)≤eG) →
    (∀j:Cube C.p,let D:=fun z=>actualForce C.frame hr hr1 (x,z) j-sample C r x Ψ A j z
      MemLp D 2 Γ ∧ rms Γ D≤eF) →
    (MemLp dW 2 Γ ∧ rms Γ dW≤eW+(∑j,|thetaW C.p r (1/2) (C.q^2) C.L u v c j|)*eF) ∧
      (MemLp dG 2 Γ ∧ rms Γ dG≤eG+(∑j,|thetaG C.p r (1/2) (C.q^2) C.L u c j|)*eF):=by
  intro y ΘW ΘG dW dG HW HG HF
  exact ⟨from_source C.frame hr hr1 x Γ (thetaW C.p r (1/2) (C.q^2) C.L u v c)
     Prod.fst ΘW (sample C r x Ψ A) eW eF HW HF,
    from_source C.frame hr hr1 x Γ (thetaG C.p r (1/2) (C.q^2) C.L u c)
     Prod.snd ΘG (sample C r x Ψ A) eG eF HG HF⟩
end
end ColdStartV13.VisitGaussianPostfitThetaReader

#print axioms ColdStartV13.VisitGaussianPostfitThetaReader.renderW
#print axioms ColdStartV13.VisitGaussianPostfitThetaReader.renderG
#print axioms ColdStartV13.VisitGaussianPostfitThetaReader.reads
