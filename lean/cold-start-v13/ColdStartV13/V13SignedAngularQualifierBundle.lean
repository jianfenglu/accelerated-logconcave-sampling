import ColdStartV13.V13SignedAngularTestFromSplit
import ColdStartV13.VisitGaussianPhysicalOutput
import ColdStartV13.VisitGaussianInverseSlots
import ColdStartV13.V13SignedAngularAxisPrefixBundle
import ColdStartV13.V13SignedAngularPathEvalJet
import ColdStartV13.V13SignedAngularShapePrefixBundle
import ColdStartV13.V13SignedAngularProductBundle
import ColdStartV13.VisitGaussianLeibniz
import ColdStartV13.VisitGaussianAdmissible
import ColdStartV13.V13SignedAngularInverseSpatialBank
import ColdStartV13.VisitGaussianPhysicalLeaves
import ColdStartV13.V13SignedAngularDivGradeBundle

section
-- module fragment EntryCap
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.SignedAngularTestFromSplit
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
namespace ColdStartV13.SignedAngularEntryCap
noncomputable section
variable {ι S:Type} [Fintype ι] [DecidableEq ι] [Fintype S] [Nontrivial S]

/-- A uniform pointwise bound on every split implies a uniform
component bound, with no parameter-dependent coordinate constant.
Only this entry bound is used for polynomial domination in Fubini;
the sharper operator estimate uses the complete tested bank. -/
theorem entry_cap (T:Tensor S ι) {C:ℝ} (hC:0≤C) (H:allSplits T C) (a:S→ι):
    |T a|≤C:=by
  classical
  obtain ⟨i⟩ : Nonempty S := inferInstance
  let v:ι→ℝ:=fun j=>if j=a i then 1 else 0
  have hv:energy v=1:=by simp [energy,v,ite_pow]
  have hT:=tests_from_splits T hC H i v
  change hsNorm (testAt T i v)≤C*Real.sqrt (energy v) at hT
  rw [hv,Real.sqrt_one,mul_one] at hT
  let a₀ : {j:S // j≠i}→ι:=fun j=>a j
  have eqT:testAt T i v a₀=T a:=by
    unfold testAt
    rw [sum_eq_single (a i)]
    · have he:(fun (j:S)=>if h:j=i then a i else a₀ ⟨j,h⟩)=a:=by
        funext j
        by_cases h:j=i
        · subst j; simp
        · simp [a₀,h]
      simp [v,he]
    · intro b _ hb
      simp [v,hb]
    · simp
  have hp:(testAt T i v a₀)^2 ≤ energy ((testAt T i v):({j:S // j≠i}→ι)→ℝ):=
    single_le_sum (fun b _=>sq_nonneg (testAt T i v b)) (mem_univ a₀)
  have hh:|T a|≤hsNorm (testAt T i v):=by
    rw [←eqT,hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm]
    exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hp)
  exact hh.trans hT

theorem matrix_entry_cap (ρ:ℝ) (A:Mat ι) (w:V ι) (n:ℕ) {C:ℝ} (hC:0≤C) (H:Split (jetMatrix ρ w A n) C)
    (d:Fin n→ι) (i j:ι):|jetMatrix ρ w A n d i j|≤C:=by
  let _ : Nontrivial (Slots (Fin n)):=⟨⟨.inl (.inr PUnit.unit),.inr PUnit.unit,Sum.inl_ne_inr⟩⟩
  let u:Slots (Fin n)→ι
    | .inl (.inl l)=>d l
    | .inl (.inr _)=>i
    | .inr _=>j
  exact entry_cap _ hC H u
end
end ColdStartV13.SignedAngularEntryCap
#print axioms ColdStartV13.SignedAngularEntryCap.matrix_entry_cap

end

section
-- module fragment AtomicQual
open Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularFiberJets ColdStartV13.SignedAngularPathEvalJet
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows
open ColdStartV13.SignedAngularIntegralFamily ColdStartV13.SignedAngularEntryCap
open ColdStartV13.SignedAngularInverseSpatialBank ColdStartV13.SignedAngularFrozenGrowth
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeProduct
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.ImplicitRowVolterra
open private ColdStartV13.VisitGaussianPhysicalOutput.homogeneous from ColdStartV13.VisitGaussianPhysicalOutput
open ColdStartV13.VisitGaussianInverseSlots
namespace ColdStartV13.SignedAngularAtomicQual
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "X"=>V ι
local notation "R"=>X→L[ℝ]X
local notation "Path"=>C(UnitInterval,R)

def entryCLM (i j:ι):R→L[ℝ]ℝ:=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ X (basisDir j))

theorem path_entries_fiber (F:X→Path) (hF:ContDiff ℝ ∞ F) (i j:ι) (n:ℕ):
    FiberCN n (fun t:ℝ=>entries (fun w=>extend (F w) t) i j):=by
  have h:=evaluation_jet n F (contDiff_infty.mp hF n)
  have hT:=FiberCN.post n h (entryCLM i j)
  exact FiberCN.reparam n hT (projIcc (0:ℝ) 1 zero_le_one) continuous_projIcc

/-- A finite pointwise split ceiling at each order gives uniform bounded
derivatives on all spatial points and all prefix indices. This is purely
for differentiation under the integral; these constants are never used
in the quantitative Gaussian budget. -/
theorem uniform_from_banks {Ω:Type*} (ρ₀:ℝ) (hρ₀:0<ρ₀) (A:Ω→Mat ι) (hA:∀t,Smooth (A t))
    (hBank:∀n:ℕ,∃C:ℝ,0≤C ∧ ∀t x,Split (jetMatrix ρ₀ x (A t) n) C)
    (ρ:ℝ) (ds:List ι) (i j:ι):
    UniformGrowth (fun t=>scaledDerivatives ρ ds (A t i j)):=by
  let n:=ds.length
  obtain ⟨C,hC,H⟩:=hBank n
  let q:ℝ:=|ρ|^n*C/ρ₀^n
  refine ⟨q,by dsimp [q];positivity,0,fun t w=>?_⟩
  have h:=matrix_entry_cap ρ₀ (A t) w n hC (H t w) ds.get i j
  change |scaledDerivatives ρ₀ (List.ofFn ds.get) (A t i j) w|≤C at h
  rw [List.ofFn_get,ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ₀ ds _ (hA t i j),
    abs_mul,abs_of_nonneg (pow_nonneg hρ₀.le _)] at h
  have h':|scaledDerivatives 1 ds (A t i j) w|≤C/ρ₀^n:=
    (le_div_iff₀ (pow_pos hρ₀ n)).mpr (by simpa only [mul_comm] using h)
  change |scaledDerivatives ρ ds (A t i j) w|≤q*(1+‖w‖^2)^0
  rw [ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ ds _ (hA t i j),abs_mul,abs_pow,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_left h' (pow_nonneg (abs_nonneg ρ) n)).trans_eq (by dsimp [q,n];ring)

theorem matrix_entries_good {Ω:Type*} (ρ₀:ℝ) (hρ₀:0<ρ₀) (A:Ω→Mat ι) (hA:∀t,Smooth (A t))
    (hBank:∀n:ℕ,∃C:ℝ,0≤C ∧ ∀t x,Split (jetMatrix ρ₀ x (A t) n) C)
    (t:Ω) (i j:ι):
    Good (A t i j):=by
  refine ⟨hA t i j,fun ds=>?_⟩
  obtain ⟨C,hC,k,H⟩:=uniform_from_banks ρ₀ hρ₀ A hA hBank 1 ds i j
  exact ⟨C,hC,k,H t⟩

end
end ColdStartV13.SignedAngularAtomicQual
#print axioms ColdStartV13.SignedAngularAtomicQual.path_entries_fiber
#print axioms ColdStartV13.SignedAngularAtomicQual.uniform_from_banks

end

section
-- module fragment UniformJet
open Set Finset MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularIntegralFamily ColdStartV13.SignedAngularFiberJets
open ColdStartV13.SignedAngularCompletePrefix
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianLeibniz
open private ColdStartV13.GaussianSobolevGrowth.partial_add from ColdStartV13.GaussianSobolevGrowth
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
open private ColdStartV13.VisitGaussianPhysicalOutput.homogeneous from ColdStartV13.VisitGaussianPhysicalOutput
namespace ColdStartV13.SignedAngularUniformJet
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
variable {Ω:Type*}

structure UJet (F:Ω→E→ℝ):Prop where
  smooth:∀t,ContDiff ℝ ∞ (F t)
  grow:∀ ds,UniformGrowth (fun t=>scaledDerivatives 1 ds (F t))

theorem UJet.at_time {F:Ω→E→ℝ} (h:UJet F) (t:Ω):Good (F t):=by
  refine ⟨h.smooth t,fun ds=>?_⟩
  obtain ⟨C,hC,k,H⟩:=h.grow ds
  exact ⟨C,hC,k,H t⟩

theorem UJet.fixed {f:E→ℝ} (H:Good f):UJet (fun _ :Ω=>f):=
  ⟨fun _=>H.smooth,fun ds=>UniformGrowth.fixed (H.grow ds)⟩

theorem UJet.Grow {F:Ω→E→ℝ} (H:UJet F) (ρ:ℝ) (ds:List ι):
    UniformGrowth (fun t=>scaledDerivatives ρ ds (F t)):=by
  have hE(t:Ω):scaledDerivatives ρ ds (F t)=
      fun z=>ρ^ds.length*scaledDerivatives 1 ds (F t) z:=
    ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ ds (F t) (H.smooth t)
  simp_rw [hE]
  exact (UniformGrowth.fixed (growth_const _)).mul (H.grow _)

theorem UJet.partial {F:Ω→E→ℝ} (H:UJet F) (i:ι):UJet (fun t=>partialD i (F t)):=by
  refine ⟨fun t=>((H.at_time t).partial i).smooth,fun ds=>?_⟩
  have hE(t:Ω):scaledDerivatives 1 ds (partialD i (F t))=
      scaledDerivatives 1 (ds++[i]) (F t):=by
    rw [ColdStartV13.VisitGaussianSplitRule.append_sd]
    congr 1
    funext z
    simp [scaledDerivatives]
  simp_rw [hE]
  exact H.grow _

theorem add_jet (ds:List ι) {f g:E→ℝ} (hf:Good f) (hg:Good g):
    scaledDerivatives 1 ds (fun z=>f z+g z)=
      fun z=>scaledDerivatives 1 ds f z+scaledDerivatives 1 ds g z:=by
  induction ds with
  | nil=>rfl
  | cons i ds ih=>
    funext z
    change 1*partialD i (scaledDerivatives 1 ds _) z=_
    rw [ih]
    change 1*partialD i (scaledDerivatives 1 ds f+scaledDerivatives 1 ds g) z=_
    rw [ColdStartV13.GaussianSobolevGrowth.partial_add i z
      ((hf.scaleDer _ _).smooth.differentiable (by simp) z)
      ((hg.scaleDer _ _).smooth.differentiable (by simp) z)]
    simp [scaledDerivatives]

theorem UJet.plus {F G:Ω→E→ℝ} (H:UJet F) (K:UJet G):
    UJet (fun t z=>F t z+G t z):=by
  refine ⟨fun t=>(H.smooth t).add (K.smooth t),fun ds=>?_⟩
  have hE(t:Ω):scaledDerivatives 1 ds (fun z=>F t z+G t z)=
      fun z=>scaledDerivatives 1 ds (F t) z+scaledDerivatives 1 ds (G t) z:=
    add_jet ds (H.at_time t) (K.at_time t)
  simp_rw [hE]
  exact (H.grow _).add (K.grow _)

theorem UJet.times {F G:Ω→E→ℝ} (H:UJet F) (K:UJet G):
    UJet (fun t z=>F t z*G t z):=by
  refine ⟨fun t=>(H.smooth t).mul (K.smooth t),fun ds=>?_⟩
  let w:Fin ds.length→ι:=ds.get
  have hE(t:Ω):scaledDerivatives 1 ds (fun z=>F t z*G t z)=
      fun z=>∑ b:Fin ds.length→Bool,scaledDerivatives 1 (picks w b true) (F t) z*
        scaledDerivatives 1 (picks w b false) (G t) z:=by
    simpa only [w,List.ofFn_get] using mul_cuts 1 (F t) (G t) (H.smooth t) (K.smooth t) w
  simp_rw [hE]
  exact UniformGrowth.sum univ _ (fun b _=>(H.grow _).mul (K.grow _))

theorem UJet.minus {F G:Ω→E→ℝ} (H:UJet F) (K:UJet G):
    UJet (fun t z=>F t z-G t z):=by
  simpa only [neg_one_mul,sub_eq_add_neg] using H.plus ((UJet.fixed (good_const (-1))).times K)

theorem UJet.sum {J:Type*} (s:Finset J) (F:J→Ω→E→ℝ) (H:∀j∈s,UJet (F j)):
    UJet (fun t z=>∑j∈s,F j t z):=by
  classical
  induction s using Finset.induction with
  | empty=>simpa using (UJet.fixed (Ω:=Ω) (good_const (ι:=ι) 0))
  | insert j s hj ih=>
    simp only [sum_insert hj]
    exact (H j (mem_insert_self j s)).plus (ih (fun k hk=>H k (mem_insert_of_mem hk)))

theorem UJet.divergence {F:ι→Ω→E→ℝ} (H:∀i,UJet (F i)):
    UJet (fun t z=>divergence (fun i=>F i t) z):=
  UJet.sum univ (fun i t z=>z i*F i t z-partialD i (F i t) z)
    (fun i _=>((UJet.fixed (good_coordinate i)).times (H i)).minus ((H i).partial i))

/-- A prefix indexed by an arbitrary collection of interval endpoints
inherits the polynomial derivative ceiling uniformly. Its duration does
not affect any other path coefficient's bounded growth. -/
theorem UJet.variablePrefix (F:ℝ→E→ℝ) (hF:∀n,FiberCN n F) (H:UJet F)
    (a b:Ω→ℝ) (hab:∀t,a t≤b t) (hDur:∀t,b t-a t≤1):
    UJet (fun t z=>∫u in a t..b t,F u z):=by
  refine ⟨fun t=>contDiff_infty.mpr (fun n=>FiberCN.interval_contDiff n F (hF n) _ _),fun ds=>?_⟩
  obtain ⟨C,hC,k,HK⟩:=H.grow ds
  refine ⟨C,hC,k,fun t z=>?_⟩
  change |scaledDerivatives 1 ds (fun z=>∫u in a t..b t,F u z) z|≤C*(1+‖z‖^2)^k
  rw [prefix_derivative F hF (a t) (b t)]
  change |∫u in a t..b t,scaledDerivatives 1 ds (F u) z|≤_
  rw [intervalIntegral.integral_of_le (hab t),←integral_Icc_eq_integral_Ioc]
  let c:=C*(1+‖z‖^2)^k
  have hB:‖∫u in Icc (a t) (b t),scaledDerivatives 1 ds (F u) z‖≤
      c*(volume (Icc (a t) (b t))).toReal:=
    norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun u _=>HK u z)
  rw [Real.norm_eq_abs] at hB
  have hm:(volume (Icc (a t) (b t))).toReal≤1:=by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (hab t))]
    exact hDur t
  exact hB.trans (mul_le_of_le_one_right (by dsimp [c];positivity) hm)

end
end ColdStartV13.SignedAngularUniformJet
#print axioms ColdStartV13.SignedAngularUniformJet.UJet.variablePrefix
#print axioms ColdStartV13.SignedAngularUniformJet.UJet.divergence

end

section
-- module fragment GradeFromBanks
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.SignedAngularInverseSpatialBank ColdStartV13.SignedAngularLeafGrade
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.VisitGaussianPhysicalLeaves
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ClockMatrixInverse.pos_jet_const from ColdStartV13.ClockMatrixInverse
namespace ColdStartV13.SignedAngularGradeFromBanks
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "X"=>V K
local notation "R"=>X→L[ℝ]X

theorem from_banks {ρ R₀ C B Λ:ℝ} (hρ:0≤ρ) (hR:0<R₀) (hle:ρ≤R₀) (hC:0<C) (hB:0<B) (hΛ:0<Λ)
    (A:Mat K) (hA:Smooth A) (x:E) (L:ℕ)
    (hsl:∀s:ℕ,s≤2*L→2*(s:ℝ)*B≤Λ) (hbl:B≤Λ)
    (H:∀ w n,n≤2*L→Split (jetMatrix R₀ w A n) (C*B^n)):
    Grade ρ Λ L 0 (2*C) A x:=by
  apply leaf_grade
  intro j s hjs
  exact leaf_of_banks hρ hR hle hC hB hΛ A hA x j s _ (hsl s (by omega)) hbl hjs H

theorem const_split (ρ:ℝ) (hρ:0≤ρ) (U:R) (x:X) {C:ℝ} (hC:‖U‖≤C) (n:ℕ):
    Split (jetMatrix ρ x (entries (fun _=>U)) n) C:=by
  by_cases hn:n=0
  · subst n
    have H:=matrix_jet_price_zero ρ hρ x (fun _=>U) contDiff_const
    intro p hp hn a b
    exact (H p hp hn a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · have hz:jetMatrix ρ x (entries (fun _=>U)) n=0:=by
      funext d i j
      change ColdStartV13.ClockProductRows.jet ρ d (fun _=>U (basisDir j) i) x=0
      rw [ColdStartV13.ClockMatrixInverse.pos_jet_const ρ (Nat.pos_of_ne_zero hn) d]
      rfl
    rw [hz]
    intro p hp hn a b
    have hc:0≤C:=(norm_nonneg _).trans hC
    simp only [action,flatten,matrixTensor,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,abs_zero]
    positivity

theorem constant_grade {ρ Λ C:ℝ} (hρ:0<ρ) (hC:0<C) (hΛ:1≤Λ)
    (U:R) (hu:‖U‖≤C) (x:E) (L:ℕ) (hL:∀s:ℕ,s≤2*L→2*(s:ℝ)≤Λ):
    Grade ρ Λ L 0 (2*C) (entries (fun _=>U)) x:=by
  refine from_banks (B:=1) hρ.le hρ (le_refl _) hC zero_lt_one (zero_lt_one.trans_le hΛ)
    (entries (fun _=>U)) (entry_smooth (show ContDiff ℝ ω (fun _ : X=>U) from contDiff_const)) x L
    (fun s hs=>by simpa only [mul_one] using hL s hs) hΛ ?_
  intro w n _hn
  simpa only [one_pow,mul_one] using const_split ρ hρ.le U w hu n

end
end ColdStartV13.SignedAngularGradeFromBanks
#print axioms ColdStartV13.SignedAngularGradeFromBanks.from_banks
#print axioms ColdStartV13.SignedAngularGradeFromBanks.constant_grade

end

section
-- module fragment GradeLinear
open Set Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeProduct
open ColdStartV13.SignedAngularJoinLayout ColdStartV13.SignedAngularCompleteDivergence
open ColdStartV13.SignedAngularUniformJet ColdStartV13.SignedAngularSumTerms
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperatorAlgebra
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGaussianFixedCenter
open private ColdStartV13.VisitGaussianOperatorAlgebra.scaled from ColdStartV13.VisitGaussianOperatorAlgebra
open private ColdStartV13.VisitGaussianPhysicalOutput.homogeneous from ColdStartV13.VisitGaussianPhysicalOutput
namespace ColdStartV13.SignedAngularGradeLinear
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι

def matPlus (A B:Mat K):Mat K:=fun i j x=>A i j x+B i j x
def matScale (c:ℝ) (A:Mat K):Mat K:=fun i j x=>c*A i j x

theorem located_scale (ρ:ℝ) (x:E) (A:Mat K) (hA:∀i j,Good (A i j)) (c:ℝ) (j:ℕ)
    (u:Slots (Fin j)→K):
    locatedJet (matScale c A) ρ x j u=fun z=>c*locatedJet A ρ x j u z:=by
  funext z
  unfold locatedJet matrixTensor jetMatrix jet matScale
  rw [ColdStartV13.VisitGaussianOperatorAlgebra.scaled ρ c _ _ (hA _ _)]

theorem located_plus (ρ:ℝ) (x:E) (A B:Mat K) (hA:∀i j,Good (A i j))
    (hB:∀i j,Good (B i j)) (j:ℕ) (u:Slots (Fin j)→K):
    locatedJet (matPlus A B) ρ x j u=fun z=>locatedJet A ρ x j u z+locatedJet B ρ x j u z:=by
  funext z
  unfold locatedJet matrixTensor jetMatrix jet matPlus
  rw [ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ _ _ ((hA _ _).plus (hB _ _)).smooth]
  simp only [ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ _ _ (hA _ _).smooth,
    ColdStartV13.VisitGaussianPhysicalOutput.homogeneous ρ _ _ (hB _ _).smooth,
    ColdStartV13.SignedAngularUniformJet.add_jet _ (hA _ _) (hB _ _),mul_add]

theorem grade_scale {ρ Λ C:ℝ} (hΛ:0<Λ) (hC:0<C) {L m:ℕ} {x:E}
    (A:Mat K) (hA:∀i j,Good (A i j)) (hAg:GoodJets A ρ x) {c:ℝ} (hc:|c|≤1)
    (HA:Grade ρ Λ L m C A x):
    Grade ρ Λ L m C (matScale c A) x:=by
  intro j s hs X Y _ _ _ _ _ _ δ
  let b:=C*(j.factorial:ℝ)*Λ^j
  let T:=layout δ (locatedJet A ρ x j)
  have H:=complete_mix (ρ:=ρ) hΛ.le (fun _:PUnit.{1}=>c) (fun _=>hc) (fun _=>T)
    (fun _ _ _=>hAg _ _) (fun _=>b) (fun _=>by dsimp [b];positivity)
    (s:=s) (m:=m) (fun _=>HA j s hs X Y δ)
  have hEq:layout δ (locatedJet (matScale c A) ρ x j)=mix (fun _:PUnit.{1}=>c) (fun _=>T):=by
    funext i o z
    change locatedJet (matScale c A) ρ x j (Sum.elim o i ∘ δ) z=_
    rw [located_scale ρ x A hA]
    simp [mix,T,layout]
  rw [hEq]
  simpa only [Fintype.sum_unique,b] using H

theorem grade_add {ρ Λ a b:ℝ} (hΛ:0<Λ) (ha:0<a) (hb:0<b) {L m:ℕ} {x:E}
    (A B:Mat K) (hA:∀i j,Good (A i j)) (hB:∀i j,Good (B i j))
    (hAg:GoodJets A ρ x) (hBg:GoodJets B ρ x)
    (HA:Grade ρ Λ L m a A x) (HB:Grade ρ Λ L m b B x):
    Grade ρ Λ L m (a+b) (matPlus A B) x:=by
  intro j s hs X Y _ _ _ _ _ _ δ
  let c:=fun b₀:Bool=> (if b₀ then b else a)*(j.factorial:ℝ)*Λ^j
  let T:=fun b₀:Bool=>layout δ (locatedJet (if b₀ then B else A) ρ x j)
  have H:=complete_mix (ρ:=ρ) hΛ.le (fun _:Bool=>(1:ℝ)) (fun _=>by norm_num) T
    (fun b₀ i o=>by cases b₀ <;> first | exact hAg _ _ | exact hBg _ _) c
    (fun b₀=>by cases b₀ <;> simp only [c,Bool.false_eq_true,ite_false,ite_true] <;> positivity)
    (s:=s) (m:=m) (fun b₀=>by
      cases b₀
      · simpa only [c,T,Bool.false_eq_true,ite_false] using HA j s hs X Y δ
      · simpa only [c,T,ite_true] using HB j s hs X Y δ)
  have he:layout δ (locatedJet (matPlus A B) ρ x j)=mix (fun _:Bool=>1) T:=by
    funext i o z
    change locatedJet (matPlus A B) ρ x j (Sum.elim o i ∘ δ) z=_
    rw [located_plus ρ x A B hA hB]
    simp [mix,T,layout,add_comm]
  rw [he]
  simpa only [Fintype.sum_bool,c,Bool.false_eq_true,ite_false,ite_true,←add_mul,add_comm b a] using H

end
end ColdStartV13.SignedAngularGradeLinear
#print axioms ColdStartV13.SignedAngularGradeLinear.grade_scale
#print axioms ColdStartV13.SignedAngularGradeLinear.grade_add

end

section
-- module fragment UniformMat
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockProductRows ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeProduct
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.SignedAngularMatrixBanks ColdStartV13.SignedAngularUniformJet
open ColdStartV13.SignedAngularGradeLinear ColdStartV13.SignedAngularGradePrefix
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularActiveCommutator
open ColdStartV13.SignedAngularFrozenGrowth ColdStartV13.SignedAngularFiberJets
open ColdStartV13.ImplicitRowBlockLift
namespace ColdStartV13.SignedAngularUniformMat
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "W"=>V (Bool×ι)
local notation "N"=>Bool×ι
variable {Ω:Type*}

def UMat (A:Ω→Mat K):Prop:=∀i j,UJet (fun t=>A t i j)

theorem UMat.smooth {A:Ω→Mat K} (H:UMat A) (t:Ω):Smooth (A t):=
  fun i j=>(H i j).smooth t

theorem UMat.goodEntries {A:Ω→Mat K} (H:UMat A) (t:Ω) (i j:K):Good (A t i j):=
  (H i j).at_time t

theorem UMat.goodJets {A:Ω→Mat K} (H:UMat A) (ρ:ℝ) (x:E) (t:Ω):GoodJets (A t) ρ x:=by
  intro j u
  let di:=List.ofFn (fun d:Fin j=>u (.inl (.inl d)))
  let a:=u (.inl (.inr PUnit.unit))
  let b:=u (.inr PUnit.unit)
  change Good (scaledDerivatives ρ di (A t a b) ∘ pull x)
  exact fixed_center_good _ _ ((H.goodEntries t a b).scaleDer _ _)

theorem UMat.mul {A B:Ω→Mat K} (H:UMat A) (J:UMat B):
    UMat (fun t=>matProduct (A t) (B t)):=by
  intro i j
  exact UJet.sum univ (fun k t z=>A t i k z*B t k j z)
    (fun k _=>(H i k).times (J k j))

theorem UMat.tr {A:Ω→Mat K} (H:UMat A):UMat (fun t=>tr (A t)):=
  fun i j=>H j i

theorem UMat.plus {A B:Ω→Mat K} (H:UMat A) (J:UMat B):
    UMat (fun t=>matPlus (A t) (B t)):=
  fun i j=>(H i j).plus (J i j)

theorem UMat.scale {A:Ω→Mat K} (H:UMat A) (c:ℝ):
    UMat (fun t=>matScale c (A t)):=
  fun i j=>(UJet.fixed (good_const c)).times (H i j)

theorem UMat.gradDiv {A:Ω→Mat K} (H:UMat A) (ρ:ℝ):
    UMat (fun t=>actualGradDiv ρ (A t)):=by
  intro i j
  have h(k:K):UJet (fun t=>zeroCenter (noiseRow (A t) i) k):=by
    rcases k with ⟨b,k⟩
    cases b
    · exact UJet.fixed (good_const 0)
    · exact H i _
  exact (UJet.fixed (good_const ρ)).times (((UJet.fixed (good_const ρ)).times
    (UJet.divergence h)).partial j)

theorem UMat.integrate {A:ℝ→Mat K} (H:UMat A)
    (hF:∀i j n,FiberCN n (fun t=>A t i j))
    (l b:Ω→ℝ) (hlb:∀t,l t≤b t) (hDur:∀t,b t-l t≤1):
    UMat (fun t=>integrateMatrix (l t) (b t) A):=
  fun i j=>UJet.variablePrefix (fun t=>A t i j) (hF i j) (H i j) l b hlb hDur

end
end ColdStartV13.SignedAngularUniformMat
#print axioms ColdStartV13.SignedAngularUniformMat.UMat.goodJets
#print axioms ColdStartV13.SignedAngularUniformMat.UMat.gradDiv
#print axioms ColdStartV13.SignedAngularUniformMat.UMat.integrate

end

section
-- module fragment TwoLegGrade
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeLinear
open ColdStartV13.SignedAngularGradePrefix ColdStartV13.SignedAngularGradePrefixQual
open ColdStartV13.SignedAngularUniformMat ColdStartV13.SignedAngularUniformJet
open ColdStartV13.SignedAngularSumTerms ColdStartV13.SignedAngularFiberJets
open ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularTwoLegGrade
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "M"=>Mat K
abbrev LegField (S:Type) [Fintype S] := Bool→UnitInterval→Mat S

def clipped (A:LegField K) (b:Bool) (u:ℝ):M :=
  A b (projIcc (0:ℝ) 1 zero_le_one u)

def primitive (r:ℝ) (A:LegField K) (b:Bool) (u:UnitInterval):M :=
  matScale (r/2) (if b then matPlus (integrateMatrix 0 1 (clipped A false))
      (integrateMatrix 0 u (clipped A true))
    else integrateMatrix 0 u (clipped A false))

theorem grade_mono {ρ Λ C D:ℝ} (hΛ:0<Λ) (hC:0<C) (hCD:C≤D)
    {L m:ℕ} {x:E} {A:M} (H:Grade ρ Λ L m C A x):
    Grade ρ Λ L m D A x:=by
  intro j s hs I O _ _ _ _ _ _ e
  exact complete_mono hΛ.le (by positivity) (by gcongr) (H j s hs I O e)

theorem prefix_good {A:LegField K} (b:Bool) {u:ℝ} (hu:0≤u) (hu':u≤1)
    (hF:∀(b:Bool) (i j:K) n,FiberCN n (fun t=>clipped A b t i j))
    (hG:∀b,UMat (clipped A b)) :
    UMat (fun _ : Unit=>integrateMatrix 0 u (clipped A b)):=
  (hG b).integrate (hF b) (fun _=>0) (fun _=>u) (fun _=>hu)
    (fun _=>by simpa only [sub_zero] using hu')

/-- Either actual original leg prefix preserves the all-cuts Gaussian
grade, with only a factor of two for the two legs. The time integration
factor r/2 is the exact physical half-interval factor, not a new score. -/
theorem physical_prefix_grade {ρ Λ C r:ℝ} (hΛ:0<Λ) (hC:0<C)
    (hr:0≤r) (hr1:r≤1) {L m:ℕ} {x:E} (A:LegField K) (b:Bool) (u:UnitInterval)
    (HA:∀ b u,Grade ρ Λ L m C (A b u) x)
    (hF:∀(b:Bool) (i j:K) n,FiberCN n (fun t=>clipped A b t i j))
    (hG:∀b,UMat (clipped A b)):
    Grade ρ Λ L m (2*C) (primitive r A b u) x:=by
  have Us (b:Bool) (u:ℝ) (hu:0≤u) (hu':u≤1):
      Grade ρ Λ L m C (integrateMatrix 0 u (clipped A b)) x:=
    matrix_prefix_graded hΛ.le hu (by simpa only [sub_zero] using hu') _ (fun t=>HA _ _) (hF b)
      (fun ρ ds i j=>(hG b i j).Grow ρ ds)
  have hscaled:|r/2|≤1:=by rw [abs_of_nonneg (by positivity)];linarith
  cases b with
  | false=>
    let F:=integrateMatrix 0 u (clipped A false)
    let Q:=prefix_good false u.2.1 u.2.2 hF hG
    have P:=grade_scale hΛ hC F (Q.goodEntries ()) (Q.goodJets ρ x ()) hscaled
      (Us false u u.2.1 u.2.2)
    simpa only [primitive,Bool.false_eq_true,ite_false,F] using (grade_mono hΛ hC (show C≤2*C by linarith) P)
  | true=>
    let F:=integrateMatrix 0 1 (clipped A false)
    let G:=integrateMatrix 0 u (clipped A true)
    let Q:=prefix_good false zero_le_one le_rfl hF hG
    let R:=prefix_good true u.2.1 u.2.2 hF hG
    have P:=grade_add hΛ hC hC F G (Q.goodEntries ()) (R.goodEntries ())
      (Q.goodJets ρ x ()) (R.goodJets ρ x ()) (Us false 1 zero_le_one le_rfl) (Us true u u.2.1 u.2.2)
    have QP:=Q.plus R
    have J:=grade_scale hΛ (add_pos hC hC) (matPlus F G) (QP.goodEntries ()) (QP.goodJets ρ x ()) hscaled P
    simpa only [primitive,ite_true,two_mul] using J

end
end ColdStartV13.SignedAngularTwoLegGrade
#print axioms ColdStartV13.SignedAngularTwoLegGrade.physical_prefix_grade

end
