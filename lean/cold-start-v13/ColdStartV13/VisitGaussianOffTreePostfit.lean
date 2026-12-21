import ColdStartV13.VisitGaussianOffTreeNodeTransfer
import ColdStartV13.VisitGaussianOffTreeScheduledDerivative
import ColdStartV13.VisitGaussianOffTreeAllWeights

namespace ColdStartV13.VisitGaussianOffTreePostfit
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GainAngleRead
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeRawStencils
open ColdStartV13.VisitGaussianOffTreeClockRenderer
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable
open ColdStartV13.ImplicitRowVolterra ColdStartV13.RegSpaceForceIdentity
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def obsWeight (C:Data d) (r R δ u v c:ℝ) (b:Bool):Cube C.p→ℝ:=
  if b then thetaG C.p r δ R C.L u c else thetaW C.p r δ R C.L u v c

def obsSource (C:Data d) (r R:ℝ) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (x:E)
    (u v c:ℝ) (b:Bool) (z:Z):E:=
  let y:=Ψ u z
  if b then A (tilt R C.L c) 0 x y.2
  else orderedRead A r x y.1 y.2 (time C.p R v) (tilt R C.L c)

def obsFit (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (u v c:ℝ) (b:Bool) (z:Z):E:=
  (if b then z.2 else z.1)+∑j,obsWeight C r R δ u v c b j • forceFit C h x z j

def fittedClock (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E) (u:ℝ)
    (b term:Bool) (z:Z):E:=
  clock C.p r R C.L δ u b term z (forceFit C h x z)

def trueClock {d:ℕ} (φ:V (Fin d)≃V (Fin d)) (Ψ:ℝ→(V (Fin d)×V (Fin d))→V (Fin d)×V (Fin d))
    (u:ℝ) (b term:Bool) (z:V (Fin d)×V (Fin d)):V (Fin d):=
  VisitFreshSignedEndpoint.read φ b term (Ψ u z)

theorem true_deriv (C:Data d) {r R δ:ℝ}
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ)
    (x:E) (hφ:ContDiff ℝ 1 (φ x)) (u:ℝ) (hu:u∈unit) (b term:Bool) (z:Z):
    HasDerivAt (fun t=>trueClock (φ x) (Ψ x) t b term z)
      (fderiv ℝ (VisitFreshSignedEndpoint.read (φ x) b term) (Ψ x u z)
        (VisitCoefficientLightOrbitUnique.vector C.U C.a r (endpoint R) x δ
          (fun y t=>A t 0 y.1 y.2) (φ x) (Ψ x u z))) u:=by
  have hc:ContDiff ℝ 1 (VisitFreshSignedEndpoint.read (φ x) b term):=by
    cases b
    · cases term
      · exact contDiff_fst
      · exact hφ.comp contDiff_fst
    · exact contDiff_snd
  exact (hc.differentiable one_ne_zero (Ψ x u z)).hasFDerivAt.comp_hasDerivAt u
    (((HG.2.2.2 x).2 u hu).2 z)

theorem reprice {I:Type} [Fintype I] (w:I→ℝ) (D Q:Z→E) (Δ:I→Z→E) (e eF a:ℝ)
    (heF:0≤eF)
    (hD:MemLp D 2 Γ ∧ rms Γ D≤e) (hΔ:∀j,MemLp (Δ j) 2 Γ ∧ rms Γ (Δ j)≤eF)
    (hw:∑j,|w j|≤a) (eq:∀z,Q z=D z+∑j,w j • Δ j z):
    MemLp Q 2 Γ ∧ rms Γ Q≤e+a*eF:=by
  have hM:=mem_linear Γ w Δ D Q (fun j=>(hΔ j).1) hD.1 eq
  have hE:=linear_error Γ w Δ (fun j=>(hΔ j).1) D Q hD.1 hM eq
  refine ⟨hM,hE.trans (add_le_add hD.2 ?_)⟩
  calc _≤∑j,|w j| * eF:=sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hΔ j).2 (abs_nonneg _))
       _=(∑j,|w j|)*eF:=by rw [Finset.sum_mul]
       _≤_:=mul_le_mul_of_nonneg_right hw heF

set_option maxHeartbeats 1100000 in
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{dim:ℕ}(C:Data dim),Amin≤C.A→∀{r R δ:ℝ}(h:Valid C r R δ),
      let D:=base C
      let Vd:=V (Fin dim)
      let γ:=Measure.prod (stdGaussian Vd) (stdGaussian Vd)
      ∃ A φ Ψ,Genuine C r R δ A φ Ψ ∧ (∀x:Vd,ContDiff ℝ 1 (φ x)) ∧ ∀x:Vd,
        ∃Y Q:Cube C.p→GainInput (J:=Bool) (ι:=Fin dim)→C(UnitInterval,Vd),
        (∀j y,Y j y=affine r (tAt C.p R j) (θAt C.p R C.L j) y+
          orderedOp r (tAt C.p R j) (θAt C.p R C.L j) (Q j y)) ∧
        (∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
          (width r (tAt C.p R j) (θAt C.p R C.L j) u) (Y j y u)) ∧
        (∀j:Cube C.p,
          let DC:=fun z=>fit C h x z j-table Y r x (Ψ x) j z
          let DQ:=fun z=>forceFit C h x z j-sampled C r R x A (Ψ x) j z
          (MemLp DC 2 γ ∧ rms γ DC≤D⁻¹^target) ∧
          (MemLp DQ 2 γ ∧ rms γ DQ≤D⁻¹^target)) ∧
        (∀u∈unit,∀v∈unit,∀c∈unit,∀b:Bool,
          let X:=fun z=>obsFit C h x u v c b z-obsSource C r R A (Ψ x) x u v c b z
          MemLp X 2 γ ∧ rms γ X≤D⁻¹^target) ∧
        (∀u∈unit,∀dot b term:Bool,
          let X:=fun z=>if dot then deriv (fun t=>fittedClock C h x t b term z) u-
              deriv (fun t=>trueClock (φ x) (Ψ x) t b term z) u
            else fittedClock C h x u b term z-trueClock (φ x) (Ψ x) u b term z
          MemLp X 2 γ ∧ rms γ X≤D⁻¹^target):=by
  let n:=target+51
  let B:=n+20
  refine ⟨max 8040 (2*(2*(n+28)+3)+1),?_⟩
  intro d C hA r R δ h D Vd μ
  have hA₀:8040≤C.A:=(le_max_left _ _).trans hA
  have hn:2*(2*(n+28)+3)+1≤C.A:=(le_max_right _ _).trans hA
  have hB:2*(2*(B+8)+3)+1≤C.A:=by simpa only [B,Nat.add_assoc,show 20+8=28 by decide] using hn
  have hr:=radius_pos C h
  have hR:=ratio_pos C h
  have hD₂:2≤D:=(VisitGaussianOffTreeFitScale.budget C h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi).2.2.1
  have hD:0<D:=lt_of_lt_of_le (by norm_num) hD₂
  have h1D:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  let e:=D⁻¹^n
  have he:0≤e:=pow_nonneg (inv_nonneg.mpr hD.le) _
  have hde:4*e≤D⁻¹^target:=by
    have hd:D⁻¹≤1/2:=by rw [one_div];exact (inv_le_inv₀ hD (by norm_num)).2 hD₂
    dsimp only [e,n]
    rw [pow_add,←mul_assoc]
    calc _≤(4*D⁻¹^target)*(1/2:ℝ)^51:=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hD.le) hd _) (by positivity)
         _≤D⁻¹^target:=by
          have hSmall:(1/2:ℝ)^51≤(1/2:ℝ)^2:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
          have H:=mul_le_mul_of_nonneg_left hSmall (show 0≤4*D⁻¹^target by positivity)
          nlinarith only [H]
  have hRead:e+D^48*(4*e)≤D⁻¹^target:=by
    have h5:5≤D^3:=(by norm_num:(5:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) hD₂ _)
    have hD48:1≤D^48:=one_le_pow₀ h1D
    have hcoef:1+4*D^48≤D^51:=calc
      _≤5*D^48:=by linarith only [hD48]
      _≤D^3*D^48:=mul_le_mul_of_nonneg_right h5 (by positivity)
      _=_:=by ring
    have hf:D^51*e=D⁻¹^target:=by dsimp only [e,n];rw [pow_add,inv_pow];field_simp
    exact (show e+D^48*(4*e)=(1+4*D^48)*e by ring).le.trans
      ((mul_le_mul_of_nonneg_right hcoef he).trans_eq hf)
  obtain ⟨A,φ,Ψ,HG,hA',hEven,hP,hφ⟩:=VisitGaussianOffTreeOrbit.actual C hr h.radius_hi hR h.ratio_hi (δ:=δ)
  refine ⟨A,φ,Ψ,HG,(fun x=>(hφ x).1),?_⟩
  intro x
  have Raw:=VisitGaussianOffTreeRawStencils.actual C B hA₀ hB h.radius h.radius_hi
    h.speed h.scale h.ratio h.ratio_hi A φ Ψ HG x hA' hEven hP (hφ x)
  have hAbs:=VisitGaussianOffTreeReadRates.stencils C h n
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have HW:∀u∈unit,∀v∈unit,∀c∈unit,MemLp (W C r R δ x A (Ψ x) u v c) 2 μ ∧
      rms μ (W C r R δ x A (Ψ x) u v c)≤e:=by
    intro u hu v hv c hc
    have H:=(Raw u hu v hv c hc).1
    exact ⟨H.1,H.2.trans (by simpa only [B,show 20+8=28 by decide,Nat.add_assoc] using hAbs.1)⟩
  have HGs:∀u∈unit,∀c∈unit,MemLp (G C r R δ x A (Ψ x) u c) 2 μ ∧
      rms μ (G C r R δ x A (Ψ x) u c)≤e:=by
    intro u hu c hc
    have H:=(Raw u hu 0 h0 c hc).2
    exact ⟨H.1,H.2.trans (by simpa only [B,show 20+8=28 by decide,Nat.add_assoc] using hAbs.2)⟩
  obtain ⟨Y,Q,hY,hQ,H_Q⟩:=VisitGaussianOffTreeNodeTransfer.actual C h A φ Ψ HG x e he HW HGs
  let Δ:=fun j z=>forceFit C h x z j-sampled C r R x A (Ψ x) j z
  have mΔ(j:Cube C.p):MemLp (Δ j) 2 μ ∧ rms μ (Δ j)≤4*e:=(H_Q j).2
  have Hobs(u:ℝ)(hu:u∈unit)(v:ℝ)(hv:v∈unit)(c:ℝ)(hc:c∈unit)(vert:Bool):
      let X:=fun z=>obsFit C h x u v c vert z-obsSource C r R A (Ψ x) x u v c vert z
      MemLp X 2 μ ∧ rms μ X≤D⁻¹^target:=by
    intro X
    let w:=obsWeight C r R δ u v c vert
    let g:=if vert then G C r R δ x A (Ψ x) u c else W C r R δ x A (Ψ x) u v c
    have hg:MemLp g 2 μ ∧ rms μ g≤e:=by
      cases vert
      · exact HW u hu v hv c hc
      · exact HGs u hu c hc
    have hw:(∑j,|w j|)≤D^48:=by
      cases vert
      · exact (VisitGaussianOffTreeAllWeights.horizontal C h hu hv hc).trans
          (pow_le_pow_right₀ h1D (by decide))
      · exact (VisitGaussianOffTreeReadRates.grow C h hu hc).trans
          (pow_le_pow_right₀ h1D (by decide))
    have eq(z:Vd×Vd):X z=g z+∑j,w j • Δ j z:=by
      cases vert <;> simp only [X,g,w,obsFit,obsSource,obsWeight,G,W,Δ,
        Bool.false_eq_true,ite_true,ite_false,smul_sub,Finset.sum_sub_distrib] <;> abel
    have H:=reprice w g X Δ e (4*e) (D^48) (by positivity) hg mΔ hw eq
    exact ⟨H.1,H.2.trans hRead⟩
  refine ⟨Y,Q,hY,hQ,?_,Hobs,?_⟩
  · intro j DC DQ
    exact ⟨⟨(H_Q j).1.1,(H_Q j).1.2.trans hde⟩,⟨(H_Q j).2.1,(H_Q j).2.2.trans hde⟩⟩
  · intro u hu dot vert term X
    cases dot
    · have hv:side term∈unit:=by cases term <;> norm_num [side,unit]
      have Heq(z:Vd×Vd):X z=
          obsFit C h x u (side term) (1/2) vert z-
            obsSource C r R A (Ψ x) x u (side term) (1/2) vert z:=by
        cases vert <;> cases term <;>
          simp only [X,fittedClock,clock,obsFit,obsSource,obsWeight,trueClock,VisitFreshSignedEndpoint.read,
            Bool.false_eq_true,ite_true,ite_false,side,tilt,sub_self,mul_zero,time_zero,time_one,
            orderedRead,shiftedCenter,zero_smul,add_zero,HG.1,HG.2.2.1 x]
      rw [show X=(fun z=>obsFit C h x u (side term) (1/2) vert z-
        obsSource C r R A (Ψ x) x u (side term) (1/2) vert z) from funext Heq]
      exact Hobs u hu _ hv _ hmid vert
    · let w:=rate C.p r R C.L δ u vert term
      let g:=VisitGaussianOffTreeScheduledDerivative.err C r R δ A (φ x) (Ψ x) x u vert term
      have hg:MemLp g 2 μ ∧ rms μ g≤e:=
        VisitGaussianOffTreeScheduledDerivative.actual C n hA₀ hn h A φ Ψ HG x hA' hEven hP (hφ x) u hu vert term
      have hw:(∑j,|w j|)≤D^48:=VisitGaussianOffTreeAllWeights.derivative C h hu vert term
      have eq(z:Vd×Vd):X z=g z+∑j,w j • Δ j z:=by
        have h1:HasDerivAt (fun t=>fittedClock C h x t vert term z)
            (∑j,w j • forceFit C h x z j) u:=clock_deriv C.p r R C.L δ u vert term z (forceFit C h x z)
        simp only [X,ite_true,h1.deriv,(true_deriv C A φ Ψ HG x (hφ x).1 u hu vert term z).deriv,
          g,VisitGaussianOffTreeScheduledDerivative.err,Δ,w,smul_sub,Finset.sum_sub_distrib]
        abel
      have H:=reprice w g X Δ e (4*e) (D^48) (by positivity) hg mΔ hw eq
      exact ⟨H.1,H.2.trans hRead⟩
end
end ColdStartV13.VisitGaussianOffTreePostfit

#print axioms ColdStartV13.VisitGaussianOffTreePostfit.actual
