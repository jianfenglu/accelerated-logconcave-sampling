import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainUpperNativeMark
import ColdStartV13.VisitSpareTranslation
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitNativePairAdjoints

/-! First-order momentum calculus for the exact upper native log-ratio.
The source is the original physical chart/old phase; this does not
construct its Haar disintegration. The precise side-constant likelihood
identity is supplied by the canonical original-law donor separately. -/

namespace ColdStartV13.V0808GainUpperScalarSpareRaw
open Set Filter MeasureTheory InnerProductSpace WithLp
open scoped RealInnerProductSpace
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitSpareTranslation ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence ColdStartV13.VisitComplementDensity
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1050000
theorem inner_atom {d n : ℕ} (j : Fin n) (y : State d n) (v : Space d) :
    ⟪y.2,(atom j v).2⟫_ℝ=⟪peek j y,v⟫_ℝ := by
  change ⟪y.2,(lift (basis j)) v⟫_ℝ=_
  rw [← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  ext i
  rw [basis_adjoint]
  rfl
theorem read_atom {d n : ℕ} (a : Fin n→ℝ) (j : Fin n) (v : Space d) :
    (lift a).adjoint ((atom j v).2)=a j • v := by
  ext i
  simp only [adjoint_apply_coord]
  have hh (k : Fin n) : (atom j v).2 (k,i)=basis j k*v i := lift_apply _ _ _
  simp only [hh,basis,ite_mul,one_mul,zero_mul, mul_ite,mul_zero, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl
def momentum {d n : ℕ} (k : Joint (Space d)→ℝ) (c : Fin n→ℝ) (x : State d n) :=
  gradient (fun y=>mid k (x.1,y)) ((lift c).adjoint x.2)
theorem ref_spare {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (j : Fin n) (hD : ∀v,D (atom j v).2=0) (x : State d n) (v : Space d) :
    fderiv ℝ (Real.log ∘ ref P r D) x (atom j v) = -⟪peek j x,v⟫_ℝ := by
  let K : State d n→L[ℝ]Space d :=
    ContinuousLinearMap.fst ℝ _ _ + D.comp (ContinuousLinearMap.snd ℝ _ _)
  let p := ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)
  let f := logDensity P r
  let g := fun y : ArraySpace n d=>Real.log (stdDensity y)
  have he : Real.log ∘ ref P r D = (f ∘ K)+(g ∘ p) := by
    funext y; exact Real.log_mul ((gaussian_density_contDiff_pos P hr).2 _).ne' (stdDensity_pos _).ne'
  have hf := ((logDensity_contDiff P hr 2).differentiable (by norm_num) (K x)).hasFDerivAt.comp x K.hasFDerivAt
  have hg := (((stdDensity_contDiff (E:=ArraySpace n d)).log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num) (p x)).hasFDerivAt.comp x p.hasFDerivAt
  rw [he,(hf.add hg).fderiv]
  change fderiv ℝ f (K x) (K (atom j v)) + fderiv ℝ g x.2 (atom j v).2 = _
  have hz : K (atom j v)=0 := by change 0+D (atom j v).2=0; rw [hD,add_zero]
  rw [hz,map_zero,zero_add,show g = (fun z=>Real.log (stdDensity z)) from rfl,log_std_fderiv,inner_atom]
theorem logdet_atom {d n : ℕ} (C : State d n≃State d n)
    (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (j : Fin n) (h : ∀ x w,C (x+atom j w)=C x+atom j w) (x : State d n) (v : Space d) :
    fderiv ℝ (logdet C) x (atom j v)=0 := by
  let a := atom j v
  have hf (u : ℝ) : logdet C (x+u • a)=logdet C x := by
    have hd := derivative_invariant C (hC.differentiable (by norm_num)) (atom j (u • v)) (fun y=>h y (u • v)) x
    rw [map_smul] at hd
    exact congrArg (fun F : State d n→L[ℝ]State d n=>Real.log |F.det|) hd
  have hin : HasDerivAt (fun u : ℝ=>x+u • a) a 0 := by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have hd : HasFDerivAt (logdet C) (fderiv ℝ (logdet C) x) (x+(0:ℝ) • a) := by
    simpa only [zero_smul,add_zero] using (logdet_diff hC hi x).hasFDerivAt
  have hd' : HasDerivAt (fun u : ℝ=>logdet C (x+u • a)) (fderiv ℝ (logdet C) x a) 0 := HasFDerivAt.comp_hasDerivAt (l:=logdet C) (f:=fun u : ℝ=>x+u • a) 0 hd hin
  exact hd'.unique ((hasDerivAt_const (0:ℝ) (logdet C x)).congr_of_eventuallyEq
    (Eventually.of_forall hf))
theorem score {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (c : Fin n→ℝ) (C : State d n≃State d n) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (j : Fin n) (hD : ∀v,D (atom j v).2=0)
    (hS : ∀x,peek j (C x)=peek j x) (h : ∀ x w,C (x+atom j w)=C x+atom j w)
    (x : State d n) (v : Space d) :
    let L := fun y=>Real.log (obs C (raw k c) y / ref P r D y)
    dir L (atom j v) (C x) = c j * ⟪momentum k c x,v⟫_ℝ := by
  intro L
  let l := Real.log ∘ obs C (raw k c)
  let q := Real.log ∘ ref P r D
  have H := raw_jets k hk hpos c
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have HO := VisitFullArrayChart.positive_C2_density_of_chart m C hC hi _ H.1 H.2
  have HQ := reference_density P hr D
  have hL : L=l-q := funext (fun y=>Real.log_div (HO.2.2 y).ne' (HQ.2.2 y).ne')
  have hd := (HO.2.1.log (fun y=>(HO.2.2 y).ne')).differentiable (by norm_num)
  have hq := (HQ.2.1.log (fun y=>(HQ.2.2 y).ne')).differentiable (by norm_num)
  have hp := log_pull (hC.differentiable (by norm_num)) (hi.differentiable (by norm_num)) (raw k c) (fun y=>(H.2 y).ne')
  have hab := ((hd (C x)).hasFDerivAt.comp x ((hC.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  have hab' := ((((H.1.log (fun y=>(H.2 y).ne')).differentiable (by norm_num) x).hasFDerivAt).sub
    ((logdet_diff (hC.of_le (by norm_num)) (hi.differentiable (by norm_num)) x).hasFDerivAt)).fderiv
  have hab'' : fderiv ℝ l (C x) (atom j v) = fderiv ℝ (Real.log ∘ raw k c) x (atom j v) := by
    have hh := congrArg (fun T : State d n→L[ℝ]ℝ=>T (atom j v)) hab
    change (fderiv ℝ ((Real.log ∘ obs C (raw k c)) ∘ C) x) (atom j v) =
      (fderiv ℝ l (C x) ∘SL fderiv ℝ C x) (atom j v) at hh
    have heq : fderiv ℝ (l ∘ C) x=
      fderiv ℝ (fun y=>Real.log (raw k c y)-logdet C y) x := congrArg (fun g : State d n→ℝ=>fderiv ℝ g x) hp
    have hp' : fderiv ℝ (fun y=>Real.log (raw k c y)-logdet C y) x =_ := hab'
    change fderiv ℝ (l ∘ C) x (atom j v)=_ at hh
    rw [heq,hp'] at hh
    change _-fderiv ℝ (logdet C) x (atom j v) = fderiv ℝ l (C x) (fderiv ℝ C x (atom j v)) at hh
    rw [logdet_atom C (hC.of_le (by norm_num)) (hi.differentiable (by norm_num)) j h x v,
      directional_atom C (hC.differentiable (by norm_num)) j h x v,sub_zero] at hh
    exact hh.symm
  have hD' : fderiv ℝ (l-q) (C x)=fderiv ℝ l (C x)-fderiv ℝ q (C x) :=
    ((hd (C x)).hasFDerivAt.sub (hq (C x)).hasFDerivAt).fderiv
  rw [dir,hL,hD',sub_apply,hab'']
  change _-fderiv ℝ (Real.log ∘ ref P r D) (C x) (atom j v)=_
  rw [ref_spare P hr D j hD,hS]
  change fderiv ℝ (Real.log ∘ raw k c) (x.1,x.2) (0,(atom j v).2) - -⟪peek j x,v⟫_ℝ = _
  rw [input_spatial k hk hpos c x.1 x.2,inner_atom]
  let g := fun y=>mid k (x.1,y)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hg : ContDiff ℝ 2 g := ((hk.log (fun y=>(hpos y).ne')).comp T.contDiff).comp (contDiff_const.prodMk contDiff_id)
  have hdG := ((hg.differentiable (by norm_num) ((lift c).adjoint x.2)).hasFDerivAt.comp x.2 (lift c).adjoint.hasFDerivAt).fderiv
  change fderiv ℝ (g ∘ (lift c).adjoint) x.2 (atom j v).2 - ⟪peek j x,v⟫_ℝ - -⟪peek j x,v⟫_ℝ=_
  rw [hdG,ContinuousLinearMap.comp_apply,read_atom,map_smul,smul_eq_mul,← inner_gradient_left]
  simp only [momentum,g]; ring
end
end ColdStartV13.V0808GainUpperScalarSpareRaw

namespace ColdStartV13.V0808GainUpperScalarSpare
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

/-- The exact equality on a fixed erased side is before any absolute
value or quantitative estimate. The additive constant is the true
side mass/reference normalization and has zero spare derivative. -/
theorem pointwise (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (j : Fin n) (hD : ∀o,D (atom j o).2=0) (hRead : ∀y,peek j (E y)=peek j y)
    (hShift : ∀y o,E (y+atom j o)=E y+atom j o)
    (a : A) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀z,0<k z)
    (b : Fin n→ℝ) (p : ℝ) (hβ : precisionGain p≠0)
    (U : X×X→ℝ) (c : ℝ)
    (hLog : U=(fun q : X×X=>
      Real.log (obs E (raw k b) ((q.1,a)+atom j q.2)/ref P r D ((q.1,a)+atom j q.2))+c)) :
    ∀q : X×X,momScore U q=(precisionGain p*b j) • observedMark k p b E ((q.1,a)+atom j q.2) := by
  let f := obs E (raw k b)
  let L := fun y : S=>Real.log (f y/ref P r D y)
  let fill := fun q : X×X=>(q.1,a)+atom j q.2
  let μ := vol d n
  let : μ.IsAddHaarMeasure := by dsimp [μ,vol]; infer_instance
  obtain ⟨hRaw,hRawPos⟩ := raw_jets k hk hK b
  obtain ⟨_,hF,hFp⟩ := VisitFullArrayChart.positive_C2_density_of_chart μ E hE hI _ hRaw hRawPos
  have hRef := reference_density P hr D
  have hL : ContDiff ℝ 2 L :=
    (hF.div hRef.2.1 (fun w=>(hRef.2.2 w).ne')).log
      (fun w=>(div_pos (hFp w) (hRef.2.2 w)).ne')
  have hFill : ContDiff ℝ 2 fill :=
    (contDiff_fst.prodMk contDiff_const).add ((atom j).contDiff.comp contDiff_snd)
  have hUc : U=(fun q=>L (fill q)+c) := hLog
  have hU : ContDiff ℝ 2 U := by
    rw [hUc]
    exact (hL.comp hFill).add contDiff_const
  intro q
  have hOld : momScore U q=b j • V0808GainUpperNativeMark.rawMark k b (E.symm (fill q)) := by
    apply ext_inner_right ℝ
    intro u
    rw [momScore_eq_gradient U q (hU.differentiable (by norm_num) q),
      inner_gradient_left,real_inner_smul_left]
    have hRay : HasFDerivAt (fun o : X=>fill (q.1,o)) (atom j) q.2 :=
      ((atom (d:=d) j).hasFDerivAt).const_add (q.1,a)
    have hD₁ : fderiv ℝ (fun o : X=>U (q.1,o)) q.2=
        (fderiv ℝ L (fill q)).comp (atom j) := by
      have hLc : HasFDerivAt L (fderiv ℝ L (fill q)) (fill (q.1,q.2)) :=
        (hL.differentiable (by norm_num) (fill q)).hasFDerivAt
      rw [hUc]
      exact (((hLc.comp q.2 hRay).add_const c).fderiv)
    rw [hD₁,ContinuousLinearMap.comp_apply]
    have hNative := V0808GainUpperScalarSpareRaw.score P hr D k hk hK b E hE hI
      j hD hRead hShift (E.symm (fill q)) u
    change fderiv ℝ L (E (E.symm (fill q))) (atom j u)=
      b j * ⟪V0808GainUpperNativeMark.rawMark k b (E.symm (fill q)),u⟫_ℝ at hNative
    rw [Equiv.apply_symm_apply] at hNative
    exact hNative
  rw [V0808GainUpperNativeMark.normalized k b E p hβ,smul_smul,mul_comm (b j) (precisionGain p)] at hOld
  exact hOld

end
end ColdStartV13.V0808GainUpperScalarSpare
#assert_standard_axioms ColdStartV13.V0808GainUpperScalarSpareRaw.score
#assert_standard_axioms ColdStartV13.V0808GainUpperScalarSpare.pointwise
#print axioms ColdStartV13.V0808GainUpperScalarSpare.pointwise
