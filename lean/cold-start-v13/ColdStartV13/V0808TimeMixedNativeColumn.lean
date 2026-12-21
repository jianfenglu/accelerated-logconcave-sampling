import ColdStartV13.V0808DirectT4OuterFaceRead
import ColdStartV13.V0808MixedT4RawNativeMultiplier
import ColdStartV13.VisitSparePrecisionSpeed

/-! The native root/spare derivative ratio is an identity for the one
original observed column and the one original chart. Differentiate
the original raw read once, then use the literal two linear directions. -/
namespace ColdStartV13.V0808TimeMixedNativeColumn
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit precisionGain observedColumn scaledSpare)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance spare_variance_bounds)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_initial)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitFullArrayChart (rowEquiv replaceRow)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitSpareTranslation (inverse_atom derivative_invariant directional_atom)
open ColdStartV13.VisitGainNativeSpare (read_atom)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_smooth momScore_eq_gradient)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialHeldSideHaar (face restore leftInv)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4NativeQ (column f retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockHighSpare (field)
open ColdStartV13.V0808DirectT4OuterFaceRead (radius zOld)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (injectRoot readRoot chosen)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

def L (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ) (y : D.Ambient) : ℝ :=
  Real.log (f D E p y / ref D.reference (1-t^2) (t • D.rootMap.adjoint) y)

theorem scalars (D : Inputs d) {p : ℝ} (hp : 10≤p) :
    let b := column D p
    let β := precisionGain p
    let r := radius D p
    let s := sampleLength (1/16) D.g₁ D.g₂
    0<r ∧ r^2=spareVariance D.retainedMass p ∧ β*b D.spare=r ∧ β*b D.root=s := by
  intro b β r s
  have hβ : 0<β := (precisionGain_bounds hp).1
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hβp : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
  have hV : 0<spareVariance D.retainedMass p :=
    (show (0:ℝ)<9/10 by norm_num).trans_le (spare_variance_bounds hc hc' hp).1
  have hr0 : r=Real.sqrt (spareVariance D.retainedMass p) := by
    unfold r radius spareVariance
    rw [hβp]
  have hr : 0<r := by rw [hr0]; exact Real.sqrt_pos.mpr hV
  have hr₂ : r^2=spareVariance D.retainedMass p := by rw [hr0,Real.sq_sqrt hV.le]
  refine ⟨hr,hr₂,?_,?_⟩
  · have hh := V0808ZeroClockMomentum.factor D.retainedColumn hc' hp
    change r⁻¹*b D.spare=β⁻¹ at hh
    field_simp [hr.ne',hβ.ne'] at hh
    linarith only [hh]
  · have hn : 0<D.count := by simp [Inputs.count,paddedRows]
    let i : Fin D.count := ⟨0,hn⟩
    have hi : D.root=i.castSucc := Fin.ext rfl
    change β*observedColumn (spareCompletion D.retainedColumn) D.spare β D.root=s
    rw [hi]
    simp only [Inputs.spare,observedColumn,scaledSpare,Fin.castSucc_ne_last,ite_false,
      spareCompletion,Fin.snoc_castSucc]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hβ.ne']
    change reduced (paddedCoeff D.C.p D.H D.nw D.g₁ D.g₂) D.reduction i=s
    rw [reduced,show D.reduction i=1 by simp [Inputs.reduction,rootOnly,i],one_mul]
    exact paddedCoeff_initial D.C.p D.H D.nw D.g₁ D.g₂

private theorem root_ne_spare (D : Inputs d) : D.root≠D.spare := by
  have hn : 0<D.count := by simp [Inputs.count,paddedRows]
  exact fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)

private theorem raw_difference (D : Inputs d) (E : D.Ambient≃D.Ambient)
    (r : X→X≃X) (he : E=rowEquiv D.rootMap (lift_isometry _ (basis_unit _)) r)
    (y : D.Ambient) (u : X) :
    E.symm (y+injectRoot D u)=E.symm y+injectRoot D
      (readRoot D (E.symm (y+injectRoot D u))-readRoot D (E.symm y)) := by
  let R := D.rootMap
  let A := injectRoot D
  let g : D.Ambient→X := fun z=>(r z.1).symm (R.adjoint z.2)-R.adjoint z.2
  have hA (v : X) : readRoot D (A v)=v :=
    congrArg (fun T : Op=>T v) (lift_isometry (d:=d) (basis D.root) (basis_unit D.root))
  have hr (z : D.Ambient) : E.symm z=z+A (g z) := by
    rw [he]
    exact Prod.ext (add_zero _).symm rfl
  let v := u+g (y+A u)-g y
  have hP : E.symm (y+A u)=E.symm y+A v := by
    rw [hr (y+A u),hr y]
    simp only [v,map_add,map_sub]
    abel
  rw [hP,map_add,hA,add_sub_cancel_left]

/-- The differential of the inverse along the root is supported on
the same root: the finite identity is differentiated before any
log-density is introduced. -/
private theorem inverse_root_deriv (D : Inputs d) (E : D.Ambient≃D.Ambient)
    (r : X→X≃X) (he : E=rowEquiv D.rootMap (lift_isometry _ (basis_unit _)) r)
    (hi : Differentiable ℝ E.symm) (y : D.Ambient) (u : X) :
    fderiv ℝ E.symm y (injectRoot D u)=
      injectRoot D (readRoot D (fderiv ℝ E.symm y (injectRoot D u))) := by
  let A := injectRoot D
  let P := fderiv ℝ E.symm y
  let δ : X→X := fun w=>readRoot D (E.symm (y+A w))-readRoot D (E.symm y)
  let J : Op := (readRoot D).comp (P.comp A)
  let γ : X→D.Ambient := fun w=>y+A w
  let F : D.Ambient→D.Ambient := E.symm
  have hIn : HasFDerivAt γ A 0 := A.hasFDerivAt.const_add y
  have hγ : γ 0=y := by change y+A 0=y; rw [map_zero,add_zero]
  have hAt : HasFDerivAt F P (γ 0) := by
    rw [hγ]
    exact (hi y).hasFDerivAt
  have hBase : HasFDerivAt (F ∘ γ) (P.comp A) 0 := hAt.comp 0 hIn
  have hδ : HasFDerivAt δ J 0 :=
    ((readRoot D).hasFDerivAt.comp 0 hBase).sub_const _
  have hOut : HasFDerivAt (fun w=>E.symm y+A (δ w)) (A.comp J) 0 :=
    (A.hasFDerivAt.comp 0 hδ).const_add _
  have hFun : F ∘ γ=(fun w=>E.symm y+A (δ w)) := funext (raw_difference D E r he y)
  have hOut' : HasFDerivAt (F ∘ γ) (A.comp J) 0 := by
    rw [hFun]
    exact hOut
  exact congrArg (fun H : X→L[ℝ]D.Ambient=>H u) (hBase.unique hOut')

set_option maxHeartbeats 1200000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) :
    let Z := field D E t p
    let A := injectRoot D
    let S := atom D.spare
    let r := radius D p
    ContDiff ℝ 2 (L D E t p) ∧ Differentiable ℝ Z ∧
    (∀ y u,dir (L D E t p) (S u) y=inner ℝ (Z y) u) ∧
    ∀ y u,let a := face D.spare y
      fderiv ℝ Z y (A u)=r⁻¹ • fderiv ℝ Z y (S (chosen D E (a.2.1,a.1) u)) := by
  intro Z A S r
  let k := likelihood D.C D.depth D.ξ D.hist D.step p
  let b := column D p
  let β := precisionGain p
  let s := sampleLength (1/16) D.g₁ D.g₂
  let R := D.rootMap
  let P := D.reference
  let T := t • R.adjoint
  obtain ⟨hR,_,hSp,hRo⟩ := scalars D hp
  have hβ : 0<β := (precisionGain_bounds hp).1
  have hr : 0<r := hR
  have hSp' : β*b D.spare=r := hSp
  have hRo' : β*b D.root=s := hRo
  have hProd : b D.spare*s=r*b D.root := by
    rw [←hRo',←hSp']
    ring
  have hCoef : (r⁻¹*b D.spare)*s=b D.root := by
    rw [mul_assoc,hProd,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  obtain ⟨g,_,_,_,_,_,_,_,hChart,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have hEq : E=rowEquiv R (lift_isometry _ (basis_unit _)) g := Equiv.ext hChart
  obtain ⟨hRead,hA⟩ := V0808InitialPhysicalSpareFixed.actual D.root D.spare (root_ne_spare D)
    (fun x z=>VisitRootMomentumInverse.initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) E he
  have hES (y : D.Ambient) (u : X) : E.symm (y+S u)=E.symm y+S u :=
    inverse_atom E _ (fun z=>hA z u) y
  obtain ⟨hk,hkP,_⟩ := (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  have hFr : rp.fullDensity=f D E p := V0808MixedT4NativeQ.original_f D hξ hpaths hp E hE hEi rp
  have hρ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let : IsProbabilityMeasure P := D.reference_probability
  obtain ⟨_,hRef,hRefP⟩ := VisitNativeTranslatedReference.reference_density P hρ T
  have hL : ContDiff ℝ 2 (L D E t p) := by
    unfold L
    rw [←hFr]
    exact (rp.fullSmooth.div hRef (fun y=>(hRefP y).ne')).log
      (fun y=>(div_pos (rp.fullPos y) (hRefP y)).ne')
  let W := momScore (mid k)
  have hMid : ContDiff ℝ 2 (mid k) :=
    (hk.log (fun z=>(hkP z).ne')).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff)
  have hW : ContDiff ℝ 1 W := momScore_smooth _ hMid
  have hMark (y : D.Ambient) :
      W (rawRead b (E.symm y))=VisitGainNativeSpare.momentum k b (E.symm y) :=
    momScore_eq_gradient _ _ (hMid.differentiable (by norm_num) _)
  have hField (y : D.Ambient) : Z y=b D.spare • W (rawRead b (E.symm y)) := by
    change field D E t p y=_
    rw [V0808DirectT4OuterFaceRead.spare D hξ hpaths ht hp E he rp y,hMark,
      show VisitGainNativeSpare.momentum k b (E.symm y)=β • zOld D E p y from
        V0808GainUpperNativeMark.normalized k b E p hβ.ne' y,
      smul_smul,mul_comm (b D.spare) β,hSp']
  let rawL : D.Ambient→L[ℝ](X×X) :=
    (fst ℝ X D.Erased).prod ((lift b).adjoint.comp (snd ℝ X D.Erased))
  let readChart : D.Ambient→(X×X) := rawL ∘ E.symm
  let scoreRead : D.Ambient→X := W ∘ readChart
  have hEiD : Differentiable ℝ (⇑E.symm) := hEi.differentiable (by norm_num)
  have hScoreRead : Differentiable ℝ scoreRead :=
    hW.differentiable_one.comp (rawL.differentiable.comp hEiD)
  have hZ : Differentiable ℝ Z := by
    have hEqZ : Z=b D.spare • scoreRead := funext hField
    rw [hEqZ]
    exact hScoreRead.const_smul (b D.spare)
  have hT (u : X) : T (S u).2=0 := by
    have hc : basis D.root D.spare=0 := ite_eq_right (root_ne_spare D).symm
    have hRead₀ : R.adjoint (S u).2=(0:X) := by
      change (lift (basis D.root)).adjoint ((atom D.spare u).2)=0
      rw [read_atom,hc,zero_smul]
    change t • R.adjoint (S u).2=0
    rw [hRead₀,smul_zero]
  have hf : f D E p=VisitChartContinuity.obs E (VisitAmbientGainPDE.raw k b) := by
    unfold f
    rw [max_eq_right hp]
  refine ⟨hL,hZ,?_,?_⟩
  · intro y u
    have h := VisitGainNativeSpare.score P hρ T k hk hkP b E hE hEi D.spare hT hRead hA (E.symm y) u
    rw [Equiv.apply_symm_apply] at h
    unfold L
    rw [hf,h,hField,hMark,real_inner_smul_left]
  · intro y u a
    let y₀ : D.Ambient := (a.2.1,a.1)
    let B := fderiv ℝ E.symm y
    let J : Op := ((readRoot D).comp (fderiv ℝ E.symm y₀)).comp A
    have hRestore : y=y₀+S a.2.2 := by
      calc
        y = restore D.spare a := (leftInv D.spare y).symm
        _ = y₀+S a.2.2 := Prod.ext (add_zero a.2.1).symm rfl
    have hTilt := derivative_invariant (⇑E.symm) hEiD
      (S a.2.2) (fun z=>hES z a.2.2) y₀
    have hJ : B=fderiv ℝ E.symm y₀ := by
      rw [←hRestore] at hTilt
      exact hTilt
    have hJread : readRoot D (B (A u))=J u :=
      congrArg (fun T : D.Ambient→L[ℝ]D.Ambient=>readRoot D (T (A u))) hJ
    have hRootD : B (A u)=A (J u) :=
      (inverse_root_deriv D E g hEq hEiD y u).trans (congrArg A hJread)
    have hSpareD (w : X) : B (S w)=S w :=
      directional_atom E.symm hEiD D.spare hES y w
    have hRootRead (w : X) : rawL (A w)=((0:X),b D.root • w) :=
      Prod.ext rfl (read_atom b D.root w)
    have hSpareRead (w : X) : rawL (S w)=((0:X),b D.spare • w) :=
      Prod.ext rfl (read_atom b D.spare w)
    have hChosen : chosen D E (a.2.1,a.1) u=s • J u := rfl
    have hRaw : rawL (B (A u))=r⁻¹ • rawL (B (S (chosen D E (a.2.1,a.1) u))) := by
      rw [hRootD,hSpareD,hRootRead,hSpareRead,hChosen]
      apply Prod.ext
      · exact (smul_zero _).symm
      · change b D.root • J u=r⁻¹ • (b D.spare • (s • J u))
        rw [smul_smul,smul_smul,hCoef]
    let G : (X×X)→L[ℝ]X := b D.spare • fderiv ℝ W (readChart y)
    let Wₛ : (X×X)→X := b D.spare • W
    have hG : HasFDerivAt Wₛ G (readChart y) :=
      ((hW.differentiable_one (readChart y)).hasFDerivAt).const_smul (b D.spare)
    have hIn : HasFDerivAt readChart (rawL.comp B) y :=
      rawL.hasFDerivAt.comp y (hEiD y).hasFDerivAt
    have hZ' : fderiv ℝ Z y=G.comp (rawL.comp B) := by
      have hEqZ : Z=Wₛ ∘ readChart := funext hField
      rw [hEqZ]
      exact (hG.comp y hIn).fderiv
    simp only [hZ',comp_apply]
    rw [hRaw,map_smul]

end
end ColdStartV13.V0808TimeMixedNativeColumn
#assert_standard_axioms ColdStartV13.V0808TimeMixedNativeColumn.scalars
#assert_standard_axioms ColdStartV13.V0808TimeMixedNativeColumn.actual
