import ColdStartV13.VisitGaussianOffTreeNodeTransfer
import ColdStartV13.VisitGaussianOffTreeReadRates

namespace ColdStartV13.VisitGaussianOffTreeEndG
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients ColdStartV13.QuadratureTensor
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeRawStencils
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The literal second output at u=1 of a fitted original local table.
At its central angular evaluation the vertical primitive vanishes. -/
def fitG (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (z:Z):E:=
  z.2+∑j,thetaG C.p r δ R C.L 1 (1/2) j • forceFit C h x z j

set_option maxHeartbeats 700000 in
/-- The off-physical-tree Ĝ₁−G₁* used in the weighted maximum bound of
§5, on the same two independent input Gaussians and all fixed centers. -/
theorem actual (target:ℕ):
    ∃ Amin:ℕ,∀{d:ℕ}(C:Data d),Amin≤C.A→∀{r R δ:ℝ}(h:Valid C r R δ),
      let D:=base C
      let Vd:=V (Fin d)
      let γ:=Measure.prod (stdGaussian Vd) (stdGaussian Vd)
      ∃A φ Ψ,Genuine C r R δ A φ Ψ ∧ ∀x:Vd,
        let err:=fun z=>fitG C h x z-(Ψ x 1 z).2
        MemLp err 2 γ ∧ rms γ err≤D⁻¹^target:=by
  let n:=target+43
  let B:=n+20
  refine ⟨max 8040 (2*(2*(B+8)+3)+1),?_⟩
  intro d C hA r R δ h D Vd μ
  have hconst:8040≤C.A:=(le_max_left _ _).trans hA
  have hpow:2*(2*(B+8)+3)+1≤C.A:=(le_max_right _ _).trans hA
  have hr:=radius_pos C h
  have hR:=ratio_pos C h
  let e:=D⁻¹^n
  have hD₂:2≤D:=(VisitGaussianOffTreeFitScale.budget C h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi).2.2.1
  have hD:0<D:=lt_of_lt_of_le (by norm_num) hD₂
  have he:0≤e:=pow_nonneg (inv_nonneg.mpr hD.le) _
  obtain ⟨A,φ,Ψ,HG,hA',hEven,hP,hφ⟩:=VisitGaussianOffTreeOrbit.actual C hr h.radius_hi hR h.ratio_hi (δ:=δ)
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro x
  have Raw:=VisitGaussianOffTreeRawStencils.actual C B hconst hpow h.radius h.radius_hi
    h.speed h.scale h.ratio h.ratio_hi A φ Ψ HG x hA' hEven hP (hφ x)
  have hAbs:=VisitGaussianOffTreeReadRates.stencils C h n
  have HW:∀u∈unit,∀v∈unit,∀c∈unit,MemLp (W C r R δ x A (Ψ x) u v c) 2 μ ∧
      rms μ (W C r R δ x A (Ψ x) u v c)≤e:=by
    intro u hu v hv c hc
    have H:=(Raw u hu v hv c hc).1
    exact ⟨H.1,H.2.trans (by simpa only [B,show 20+8=28 by decide,Nat.add_assoc] using hAbs.1)⟩
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have HGs:∀u∈unit,∀c∈unit,MemLp (G C r R δ x A (Ψ x) u c) 2 μ ∧
      rms μ (G C r R δ x A (Ψ x) u c)≤e:=by
    intro u hu c hc
    have H:=(Raw u hu 0 h0 c hc).2
    exact ⟨H.1,H.2.trans (by simpa only [B,show 20+8=28 by decide,Nat.add_assoc] using hAbs.2)⟩
  obtain ⟨Y,Q,_,_,H_Q⟩:=VisitGaussianOffTreeNodeTransfer.actual C h A φ Ψ HG x e he HW HGs
  intro err
  let w:=thetaG C.p r δ R C.L 1 (1/2)
  let Δ:=fun j z=>forceFit C h x z j-sampled C r R x A (Ψ x) j z
  let g:=G C r R δ x A (Ψ x) 1 (1/2)
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hg:=HGs 1 h1 (1/2) hmid
  have eQ(z:Vd×Vd):err z=g z+∑j,w j • Δ j z:=by
    simp only [err,fitG,g,G,tilt,sub_self,mul_zero,HG.1,Δ,w,smul_sub,Finset.sum_sub_distrib]
    abel
  have hm:=mem_linear μ w Δ g err (fun j=>(H_Q j).2.1) hg.1 eQ
  have cost:=linear_error μ w Δ (fun j=>(H_Q j).2.1) g err hg.1 hm eQ
  have hw:(∑j,|w j|)≤D^40:=VisitGaussianOffTreeReadRates.grow C h h1 hmid
  have H:(∑j,|w j| *rms μ (Δ j))≤D^40*(4*e):=calc
    _≤∑j,|w j| *(4*e):=sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (H_Q j).2.2 (abs_nonneg _))
    _=(∑j,|w j|)*(4*e):=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right hw (by positivity)
  have hD1:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  have h1D:1≤D^40:=one_le_pow₀ hD1
  have h5:5≤D^3:=(by norm_num:(5:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) hD₂ 3)
  have hx:1+4*D^40≤D^43:=calc
    _≤5*D^40:=by linarith only [h1D]
    _≤D^3*D^40:=mul_le_mul_of_nonneg_right h5 (by positivity)
    _=_:=by ring
  have hf:D^43*e=D⁻¹^target:=by dsimp only [e,n];rw [pow_add,inv_pow];field_simp
  refine ⟨hm,cost.trans ((add_le_add hg.2 H).trans ?_)⟩
  exact (show e+D^40*(4*e)=(1+4*D^40)*e by ring).le.trans
    ((mul_le_mul_of_nonneg_right hx he).trans_eq hf)

/-- Actual §5 stored rows discharge the numerical side hypotheses. -/
theorem valid_made (C:Data d) {depth:ℕ} {z:ColdStartV13.VisitValidity.Row}
    (h:ColdStartV13.VisitValidity.Made C.A C.k C.s 112 depth z) (hd:depth<C.k/2):
    Valid C z.r (z.ρ C.q) z.δ:=by
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h.sizes (fixed_parameters h90 C.k16 rfl C.cut) hd
  exact ⟨h1,h2,h3,h4,h5,h6⟩
end
end ColdStartV13.VisitGaussianOffTreeEndG

#print axioms ColdStartV13.VisitGaussianOffTreeEndG.actual
#print axioms ColdStartV13.VisitGaussianOffTreeEndG.valid_made
