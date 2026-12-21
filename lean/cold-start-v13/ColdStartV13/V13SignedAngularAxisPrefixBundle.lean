import ColdStartV13.V13SignedAngularIntegralEnergy
import ColdStartV13.VisitGaussianCarriedOperator
import ColdStartV13.VisitGaussianCutAction
import ColdStartV13.V13SignedAngularFiberJets
import ColdStartV13.VisitGaussianFixedCenter
import ColdStartV13.ClockDivergenceSobolev

section
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitAllGaussianEnergy ColdStartV13.SignedAngularIntegralEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianMultiplier
namespace ColdStartV13.SignedAngularIntegralFamily
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

section Family
variable {Ω:Type*} [MeasurableSpace Ω] {β:Type} [Fintype β]
variable (μ:Measure Ω) [IsFiniteMeasure μ]

/-- Uniform polynomial domination for a compact time-indexed Gaussian
fiber, including all allowed derivative words. -/
def UniformGrowth (F:Ω→E→ℝ):Prop:=
  ∃ C:ℝ,0≤C ∧ ∃ k:ℕ,∀ t z,|F t z|≤C*(1+‖z‖^2)^k

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem UniformGrowth.mul {F G:Ω→E→ℝ} (hF:UniformGrowth F) (hG:UniformGrowth G):
    UniformGrowth (fun t z=>F t z*G t z):=by
  obtain ⟨C,hC,k,hk⟩:=hF
  obtain ⟨D,hD,l,hl⟩:=hG
  refine ⟨C*D,mul_nonneg hC hD,k+l,fun t z=>?_⟩
  calc
    _ ≤ (C*(1+‖z‖^2)^k)*(D*(1+‖z‖^2)^l):=by
      rw [abs_mul]
      exact mul_le_mul (hk t z) (hl t z) (abs_nonneg _) (by positivity)
    _ = _:=by rw [pow_add];ring

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem UniformGrowth.add {F G:Ω→E→ℝ} (hF:UniformGrowth F) (hG:UniformGrowth G):
    UniformGrowth (fun t z=>F t z+G t z):=by
  obtain ⟨C,hC,k,hk⟩:=hF
  obtain ⟨D,hD,l,hl⟩:=hG
  refine ⟨C+D,add_nonneg hC hD,max k l,fun t z=>?_⟩
  have h₁:1≤1+‖z‖^2:=by linarith [sq_nonneg ‖z‖]
  calc
    _ ≤ C*(1+‖z‖^2)^k+D*(1+‖z‖^2)^l:=(abs_add_le _ _).trans (add_le_add (hk t z) (hl t z))
    _ ≤ C*(1+‖z‖^2)^(max k l)+D*(1+‖z‖^2)^(max k l):=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (le_max_right _ _)) hD)
    _ = _:=by ring

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem UniformGrowth.fixed {f:E→ℝ} (hf:PolyGrowth f):
    UniformGrowth (fun _ :Ω=>f):=by
  obtain ⟨C,hC,k,H⟩:=hf
  exact ⟨C,hC,k,fun _=>H⟩

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem UniformGrowth.sum {X:Type*} (s:Finset X) (F:X→Ω→E→ℝ) (h:∀i∈s,UniformGrowth (F i)):
    UniformGrowth (fun t z=>∑ i∈s,F i t z):=by
  classical
  induction s using Finset.induction with
  | empty=>simpa using (UniformGrowth.fixed (Ω:=Ω) (growth_const (ι:=ι) 0))
  | insert i s hi ih=>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem fiber_integrable (F:Ω→E→ℝ) (hF:Measurable (Function.uncurry F))
    (hP:UniformGrowth F) (z:E):Integrable (fun t=>F t z) μ:=by
  obtain ⟨C,hC,k,h⟩:=hP
  apply (integrable_const (C*(1+‖z‖^2)^k)).mono'
  · exact (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact ae_of_all _ fun t=>h t z

omit [DecidableEq ι] in
theorem fiber_square (F:Ω→E→ℝ) (hF:Measurable (Function.uncurry F))
    (hP:UniformGrowth F):Integrable (fun p:Ω×E=>(F p.1 p.2)^2) (μ.prod (gaussian ι)):=by
  obtain ⟨C,hC,k,h⟩:=hP
  let S:=fun z:E=>C^2*(1+‖z‖^2)^(2*k)
  have hS:PolyGrowth S:=⟨C^2,sq_nonneg C,2*k,fun z=>abs_of_nonneg (by dsimp [S];positivity) |>.le⟩
  have hm:Measurable S:=continuous_const.mul (continuous_const.add (continuous_norm.pow 2) |>.pow (2*k)) |>.measurable
  apply ((hS.integrable hm).comp_snd μ).mono'
  · exact (hF.pow_const 2).aestronglyMeasurable
  · apply ae_of_all
    intro p
    change |(F p.1 p.2)^2|≤S p.2
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (F p.1 p.2)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (h p.1 p.2) 2).trans_eq ?_
    dsimp [S]
    rw [mul_pow,←pow_mul,Nat.mul_comm k 2]

theorem integrated_family_budget (hμ:μ univ≤1) {ρ Λ M:ℝ} (hM:0≤M) (hΛ:0≤Λ)
    (F:Ω→β→E→ℝ) (G:β→E→ℝ) (n:ℕ) (hG:∀j,Good (G j))
    (hD:∀(w:Fin n→ι) j z,scaledDerivatives ρ (List.ofFn w) (G j) z=
      ∫ t,scaledDerivatives ρ (List.ofFn w) (F t j) z ∂μ)
    (hm:∀(w:Fin n→ι) j,Measurable (fun p:Ω×E=>scaledDerivatives ρ (List.ofFn w) (F p.1 j) p.2))
    (hp:∀(w:Fin n→ι) j,UniformGrowth (fun t=>scaledDerivatives ρ (List.ofFn w) (F t j)))
    (hB:∀t,familyEnergy ρ n (F t)≤Λ^(2*n)*M):
    familyEnergy ρ n G≤Λ^(2*n)*M:=by
  let U:=fun (a:(Fin n→ι)×β) t=>scaledDerivatives ρ (List.ofFn a.1) (F t a.2)
  have H:=integrated_bank μ (gaussian ι) hμ U (Λ^(2*n)*M) (by positivity)
    (fun a z=>fiber_integrable μ (U a) (hm a.1 a.2) (hp a.1 a.2) z)
    (fun a z=>fiber_integrable μ (fun t z=>(U a t z)^2) ((hm a.1 a.2).pow_const 2)
      (by simpa only [pow_two] using (hp a.1 a.2).mul (hp a.1 a.2)) z)
    (fun a=>fiber_square μ (U a) (hm a.1 a.2) (hp a.1 a.2)) (fun a=>?_ )
    (fun t=>by simpa only [familyEnergy,Fintype.sum_prod_type,price,U] using hB t)
  · simpa only [familyEnergy,price,hD,Fintype.sum_prod_type,U] using H
  · have he:(fun z=>(∫ t,U a t z ∂μ)^2)=(fun z=>(scaledDerivatives ρ (List.ofFn a.1) (G a.2) z)^2):=
      funext fun z=>congrArg (fun v:ℝ=>v^2) (hD a.1 a.2 z).symm
    rw [he]
    exact ((hG a.2).scaleDer ρ _).memSq.integrable_sq
end Family

end
end ColdStartV13.SignedAngularIntegralFamily
#print axioms ColdStartV13.SignedAngularIntegralFamily.integrated_family_budget
end

section
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitAllGaussianEnergy ColdStartV13.SignedAngularIntegralEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.SignedAngularIntegralFamily
namespace ColdStartV13.SignedAngularCompleteIntegral
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

section Operator
variable {Ω:Type*} [MeasurableSpace Ω] {α β:Type} [Fintype α] [Fintype β]
variable (μ:Measure Ω) [IsFiniteMeasure μ]

omit [DecidableEq ι] [Fintype β] [IsFiniteMeasure μ] in
theorem integral_action (T:Ω→α→β→E→ℝ) (V:α→E→ℝ) (j:β) (z:E)
    (hI:∀i,Integrable (fun t=>T t i j z) μ):
    act (fun i j z=>∫ t,T t i j z ∂μ) V j z=∫ t,act (T t) V j z ∂μ:=by
  unfold act
  rw [integral_finsetSum _ (fun i _=>(hI i).mul_const (V i z))]
  simp only [integral_mul_const]

/-- Integrating a genuine parameterized real coefficient across a prefix
preserves a complete Sobolev operator price. All carried labels are
retained, and no fresh Gaussian slot or dimension factor is introduced.
The entrywise derivative identity is the local Bochner interchange. -/
theorem complete_integral (hμ:μ univ≤1) {ρ Λ C:ℝ} (hΛ:0≤Λ)
    (s loss:ℕ) (T:Ω→α→β→E→ℝ) (A:α→β→E→ℝ)
    (hTG:∀t i j,Good (T t i j)) (hAG:∀i j,Good (A i j))
    (hD:∀ ds i j z,scaledDerivatives ρ ds (A i j) z=∫ t,scaledDerivatives ρ ds (T t i j) z ∂μ)
    (hMeas:∀ ds i j,Measurable (fun p:Ω×E=>scaledDerivatives ρ ds (T p.1 i j) p.2))
    (hGrow:∀ ds i j,UniformGrowth (fun t=>scaledDerivatives ρ ds (T t i j)))
    (H:∀t,Complete ρ Λ s loss C (T t)):
    Complete ρ Λ s loss C A:=by
  intro τ _ _
  let T':=fun t=>lift τ (T t)
  let A':=lift τ A
  have hT'(t:Ω)(i:α×τ)(j:β×τ):Good (T' t i j):=lift_good (T t) (hTG t) i j
  have hA'(i:α×τ)(j:β×τ):Good (A' i j):=lift_good A hAG i j
  have sdZero(ds:List ι):scaledDerivatives ρ ds (fun _:E=>0)=(fun _:E=>0):=by
    induction ds with
    | nil=>rfl
    | cons i ds ih=>
      rw [show scaledDerivatives ρ (i::ds) (fun _:E=>0)=(fun w=>ρ*partialD i (scaledDerivatives ρ ds (fun _:E=>0)) w) from rfl,ih]
      funext z
      change ρ * (fderiv ℝ (fun _ : E=> (0:ℝ)) z) (basisDir i)=0
      simp
  have hder(ds:List ι)(i:α×τ)(j:β×τ)(z:E):
      scaledDerivatives ρ ds (A' i j) z=∫t,scaledDerivatives ρ ds (T' t i j) z ∂μ:=by
    by_cases he:i.2=j.2
    · simpa only [A',T',lift,ite_eq_left he] using hD ds i.1 j.1 z
    · simp only [A',T',lift,ite_eq_right he,sdZero,integral_zero]
  have hm(ds:List ι)(i:α×τ)(j:β×τ):Measurable (fun p:Ω×E=>scaledDerivatives ρ ds (T' p.1 i j) p.2):=by
    by_cases he:i.2=j.2
    · simpa only [T',lift,ite_eq_left he] using hMeas ds i.1 j.1
    · simp only [T',lift,ite_eq_right he,sdZero,measurable_const]
  have hp(ds:List ι)(i:α×τ)(j:β×τ):UniformGrowth (fun t=>scaledDerivatives ρ ds (T' t i j)):=by
    by_cases he:i.2=j.2
    · simpa only [T',lift,ite_eq_left he] using hGrow ds i.1 j.1
    · simpa only [T',lift,ite_eq_right he,sdZero] using (UniformGrowth.fixed (Ω:=Ω) (growth_const (ι:=ι) 0))
  intro V hV M hM hB n hn
  let K:=fun (w:Fin n→ι) (cut:Fin n→Bool) (j:β×τ) (i:α×τ) t z=>
    scaledDerivatives ρ (picks w cut true) (T' t i j) z*scaledDerivatives ρ (picks w cut false) (V i) z
  have hKm (w:Fin n→ι) (cut:Fin n→Bool) (j:β×τ) (i:α×τ):
      Measurable (Function.uncurry (K w cut j i)) :=
    (hm _ _ _).mul (((hV i).scaleDer ρ _).smooth.continuous.measurable.comp measurable_snd)
  have hKp (w:Fin n→ι) (cut:Fin n→Bool) (j:β×τ) (i:α×τ):
      UniformGrowth (K w cut j i) :=(hp _ _ _).mul (UniformGrowth.fixed (((hV i).scaleDer ρ _).zeroOrder))
  have hEq(w:Fin n→ι)(j:β×τ)(z:E)(t:Ω):
      scaledDerivatives ρ (List.ofFn w) (act (T' t) V j) z=
      ∑ cut:Fin n→Bool,∑ i:α×τ,K w cut j i t z:=
    act_cuts ρ (T' t) V (fun i j=>(hT' t i j).smooth) (fun i=>(hV i).smooth) w j z
  have hDM(w:Fin n→ι)(j:β×τ)(z:E):
      scaledDerivatives ρ (List.ofFn w) (act A' V j) z=
        ∫t,scaledDerivatives ρ (List.ofFn w) (act (T' t) V j) z ∂μ:=by
    simp only [act_cuts ρ A' V (fun i j=>(hA' i j).smooth) (fun i=>(hV i).smooth),cutTerm]
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun cut _=>integrable_finsetSum _ (fun i _=>fiber_integrable μ _ (hKm w cut j i) (hKp w cut j i) z))]
    apply sum_congr rfl
    intro cut _
    rw [integral_finsetSum _ (fun i _=>fiber_integrable μ _ (hKm w cut j i) (hKp w cut j i) z)]
    apply sum_congr rfl
    intro i _
    rw [hder]
    exact (integral_mul_const _ _).symm
  exact integrated_family_budget μ hμ (mul_nonneg (sq_nonneg C) hM) hΛ
    (fun t=>act (T' t) V) (act A' V) n (fun j=>Good.contraction hA' hV j) hDM
    (fun w j=>by
      simp_rw [hEq]
      exact Finset.measurable_fun_sum _ fun cut _=>Finset.measurable_fun_sum _ fun i _=>hKm w cut j i)
    (fun w j=>by
      change UniformGrowth (fun t z=>scaledDerivatives ρ (List.ofFn w) (act (T' t) V j) z)
      rw [show (fun t z=>scaledDerivatives ρ (List.ofFn w) (act (T' t) V j) z)=
        (fun t z=>∑ cut:Fin n→Bool,∑ i:α×τ,K w cut j i t z) from funext fun t=>funext fun z=>hEq w j z t]
      exact UniformGrowth.sum univ _ fun cut _=>UniformGrowth.sum univ _ fun i _=>hKp w cut j i)
    (fun t=>H t τ V hV M hM hB n hn)

end Operator
end
end ColdStartV13.SignedAngularCompleteIntegral
#print axioms ColdStartV13.SignedAngularCompleteIntegral.complete_integral

end

section
open Set Filter Finset MeasureTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularFiberJets ColdStartV13.SignedAngularIntervalDivergence
open ColdStartV13.SignedAngularCompleteIntegral ColdStartV13.SignedAngularIntegralFamily
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianCarriedOperator
namespace ColdStartV13.SignedAngularCompletePrefix
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

omit [DecidableEq ι] in
theorem fiber_at_time {Y:Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n:ℕ)
    (F:ℝ→E→Y) (h:FiberCN n F) (t:ℝ):ContDiff ℝ n (F t):=by
  induction n generalizing Y with
  | zero=>
    rw [Nat.cast_zero,contDiff_zero]
    exact ((fiber_zero_iff _).mp h).comp (continuous_const.prodMk continuous_id)
  | succ n ih=>
    obtain ⟨h₀,h₁,h₂⟩:=(fiber_succ_iff n _).mp h
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    exact ⟨h₁ t,by simp,ih _ h₂⟩

theorem derivative_family (F:ℝ→E→ℝ) (h:∀n,FiberCN n F) (ρ:ℝ) (ds:List ι):
    ∀n,FiberCN n (fun t=>scaledDerivatives ρ ds (F t)):=by
  induction ds with
  | nil=>exact h
  | cons i ds ih=>
    intro n
    let L:(E→L[ℝ]ℝ)→L[ℝ]ℝ:=ρ • ContinuousLinearMap.apply ℝ ℝ (basisDir i)
    have hd:=((fiber_succ_iff n _).mp (ih (n+1))).2.2
    exact FiberCN.post n hd L

theorem prefix_derivative (F:ℝ→E→ℝ) (h:∀n,FiberCN n F) (l b:ℝ) (ρ:ℝ) (ds:List ι):
    scaledDerivatives ρ ds (fun z=>∫t in l..b,F t z)=
      fun z=>∫t in l..b,scaledDerivatives ρ ds (F t) z:=by
  induction ds with
  | nil=>rfl
  | cons i ds ih=>
    let g:=fun t=>scaledDerivatives ρ ds (F t)
    have hc:FiberCN 1 g:=derivative_family F h ρ ds 1
    obtain ⟨h₀,h₁,h₂⟩:=(fiber_succ_iff 0 g).mp hc
    have hDiff:Continuous (fun p:ℝ×E=>fderiv ℝ (g p.1) p.2):=(fiber_zero_iff _).mp h₂
    change (fun z=>ρ*partialD i (scaledDerivatives ρ ds (fun z=>∫t in l..b,F t z)) z)=_
    rw [ih]
    funext z
    have hD:=c1_interval (l:=l) (b:=b) g h₀ hDiff h₁ z
    let L:(E→L[ℝ]ℝ)→L[ℝ]ℝ:=ρ • ContinuousLinearMap.apply ℝ ℝ (basisDir i)
    change L (fderiv ℝ (fun z=>∫t in l..b,g t z) z)=∫t in l..b,L (fderiv ℝ (g t) z)
    rw [hD.fderiv]
    symm
    exact L.intervalIntegral_comp_comm (
      (hDiff.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

theorem interval_good (F:ℝ→E→ℝ) (h:∀n,FiberCN n F) {l b:ℝ} (hlb:l≤b) (hbl:b-l≤1)
    (hP:∀ ds,UniformGrowth (fun t=>scaledDerivatives 1 ds (F t))):
    Good (fun z=>∫t in l..b,F t z):=by
  refine ⟨?_,fun ds=>?_⟩
  · exact contDiff_infty.mpr (fun n=>FiberCN.interval_contDiff n F (h n) l b)
  · rw [prefix_derivative F h l b 1 ds]
    obtain ⟨C,hC,k,H⟩:=hP ds
    refine ⟨C,hC,k,fun z=>?_⟩
    change |∫ t in l..b,scaledDerivatives 1 ds (F t) z|≤C*(1+‖z‖^2)^k
    rw [intervalIntegral.integral_of_le hlb,←integral_Icc_eq_integral_Ioc]
    let f:=fun t=>scaledDerivatives 1 ds (F t) z
    let c:=C*(1+‖z‖^2)^k
    change |∫t in Icc l b,f t|≤c
    have hc:0≤c:=by dsimp [c];positivity
    have hBound: ‖∫t in Icc l b,f t‖≤c*(volume (Icc l b)).toReal:=by
      exact norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun t _=>H t z)
    rw [Real.norm_eq_abs] at hBound
    have hm:(volume (Icc l b)).toReal≤1:=by rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)];exact hbl
    exact hBound.trans (mul_le_of_le_one_right hc hm)

variable {α β:Type} [Fintype α] [Fintype β]

/-- Literal interval integral, with joint derivative and growth
conditions discharged by homogeneous fiber data before applying the
same carried Gaussian operator estimate. -/
theorem complete_prefix {ρ Λ C:ℝ} (hΛ:0≤Λ) (s loss:ℕ) {l b:ℝ} (hlb:l≤b) (hbl:b-l≤1)
    (T:ℝ→α→β→E→ℝ)
    (hF:∀i j n,FiberCN n (fun t=>T t i j))
    (hG:∀r ds i j,UniformGrowth (fun t=>scaledDerivatives r ds (T t i j)))
    (H:∀t,Complete ρ Λ s loss C (T t)):
    Complete ρ Λ s loss C (fun i j z=>∫ t in l..b,T t i j z):=by
  let μ:=volume.restrict (Icc l b)
  let _ : IsFiniteMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    (measure_Icc_lt_top (μ:=volume) (a:=l) (b:=b))⟩
  have hμ:μ univ≤1:=by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_le_one.mpr hbl
  apply complete_integral μ hμ hΛ s loss T
    (fun i j z=>∫ t in l..b,T t i j z)
  · intro t i j
    refine ⟨?_,fun ds=>?_⟩
    · apply contDiff_infty.mpr
      exact fun n=>fiber_at_time n _ (hF i j n) t
    · obtain ⟨C,hC,k,H⟩:=hG 1 ds i j
      exact ⟨C,hC,k,H t⟩
  · exact fun i j=>interval_good _ (hF i j) hlb hbl (fun ds=>hG 1 ds i j)
  · intro ds i j z
    rw [prefix_derivative _ (hF i j)]
    change (∫ t in l..b,scaledDerivatives ρ ds (T t i j) z)=∫ t,scaledDerivatives ρ ds (T t i j) z ∂μ
    simp only [intervalIntegral.integral_of_le hlb,←integral_Icc_eq_integral_Ioc,μ]
  · exact fun ds i j=>((fiber_zero_iff _).mp (derivative_family _ (hF i j) ρ ds 0)).measurable
  · exact fun ds i j=>hG ρ ds i j
  · exact H
end
end ColdStartV13.SignedAngularCompletePrefix
#print axioms ColdStartV13.SignedAngularCompletePrefix.complete_prefix
end

section
namespace ColdStartV13.SignedAngularIndependentJoin
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra ColdStartV13.VisitGaussianCarriedOperator
noncomputable section
variable {ι A B C D K:Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype K]
local notation "E"=>V ι

/-- The joined slot is an input of P and an output of Q. Both factors may
retain other inputs AND other outputs. -/
def join (P:(A×K)→C→E→ℝ) (Q:B→(D×K)→E→ℝ) (x:A×B) (y:C×D) (z:E):ℝ:=
  ∑ k,P (x.1,k) y.1 z*Q x.2 (y.2,k) z

private def eIn (A B τ:Type):((A×B)×τ)≃B×(A×τ) where
  toFun p:=(p.1.2,p.1.1,p.2)
  invFun p:=((p.2.1,p.1),p.2.2)
  left_inv _:=rfl
  right_inv _:=rfl
private def eMid (A K D τ:Type):((A×K)×(D×τ))≃((D×K)×(A×τ)) where
  toFun p:=((p.2.1,p.1.2),(p.1.1,p.2.2))
  invFun p:=((p.2.1,p.1.2),(p.1.1,p.2.2))
  left_inv _:=rfl
  right_inv _:=rfl

/-- At a completely general oriented split, composition of carried operators
on the shared slot charges exactly C_P C_Q and adds derivative losses. There
is no price for any identity factors carried from the other branch. -/
theorem complete_join {ρ Λ a b:ℝ} (s m n:ℕ) (P:(A×K)→C→E→ℝ) (Q:B→(D×K)→E→ℝ)
    (hQ:∀ i j,Good (Q i j)) (hP:Complete ρ Λ s m a P) (h:Complete ρ Λ (s+m) n b Q):
    Complete ρ Λ s (m+n) (a*b) (join P Q):=by
  intro τ _ _
  classical
  let F:=lift (D×τ) P
  let G:=reindex (eIn A B τ) (eMid A K D τ) (lift (A×τ) Q)
  let e:=Equiv.prodAssoc C D τ
  have HG:Operator ρ Λ (s+m) n b G:=reindex_operator _ _ (h (A×τ))
  have HF:Operator ρ Λ s m a F:=hP (D×τ)
  have gGood (i:(A×B)×τ) (j:(A×K)×(D×τ)):Good (G i j):=lift_good Q hQ _ _
  have H:=compose_op F G gGood HF HG
  have H':=reindex_operator (Equiv.refl ((A×B)×τ)) e H
  have he:reindex (Equiv.refl ((A×B)×τ)) e (compose F G)=lift τ (join P Q):=by
    funext x y z
    rcases x with ⟨⟨i,j⟩,u⟩;rcases y with ⟨⟨k,l⟩,v⟩
    change (∑ p:(A×K)×(D×τ), F p (k,l,v) z*G ((i,j),u) p z)=_
    calc
      _ = ∑ p:A×K,P p k z*G ((i,j),u) (p,l,v) z:=by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl;intro p _
        rw [sum_eq_single (l,v)]
        · simp [F,lift]
        · intro t _ ht;simp [F,lift,ht]
        · simp
      _ = _:=by
        rw [Fintype.sum_prod_type]
        by_cases hv:u=v
        · subst v
          rw [sum_eq_single i]
          · simp [G,reindex,eMid,eIn,lift,join]
          · intro i' _ hi
            simp [G,reindex,eMid,eIn,lift,Ne.symm hi]
          · simp
        · simp [G,reindex,eMid,eIn,lift,hv]

  exact he ▸ H'

end
end ColdStartV13.SignedAngularIndependentJoin
#print axioms ColdStartV13.SignedAngularIndependentJoin.complete_join

end

section
open Finset Set
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockDivergenceSobolev
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularActiveCommutator
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)
local notation "N"=>Bool×ι
local notation "J"=>Option Bool×ι

def pull (x:E) (z:W):X:=includeBlock none x+twoBlocks z

def zeroCenter (U:N→X→ℝ) : J→X→ℝ
  | (.none,_)=>fun _=>0
  | (.some k,i)=>U (k,i)

theorem composed_partial (x:E) (z:W) (f:X→ℝ) (h:DifferentiableAt ℝ f (pull x z)) (k:N):
    partialD k (fun z=>f (pull x z)) z=partialD (twoCoordinates k) f (pull x z):=by
  have ha:HasFDerivAt (pull x) twoBlocks z:=twoBlocks.hasFDerivAt.const_add (includeBlock none x)
  change fderiv ℝ (f ∘ pull x) z (basisDir k)=fderiv ℝ f (pull x z) (basisDir (twoCoordinates k))
  rw [(h.hasFDerivAt.comp z ha).fderiv]
  change fderiv ℝ f (pull x z) (twoBlocks (basisDir k))=_
  rw [twoBlocks_basis]

omit [DecidableEq ι] in
theorem pull_coord (x:E) (z:W) (k:N):(pull x z) (twoCoordinates k)=z k:=by
  rcases k with ⟨j,i⟩
  change (pull x z) (some j,i)=z (j,i)
  cases j <;> simp [pull,twoBlocks,includeBlock_apply,projectBlock_apply]

theorem true_divergence_restriction (x:E) (z:W) (U:N→X→ℝ)
    (h:∀k,DifferentiableAt ℝ (U k) (pull x z)):
    divergence (zeroCenter U) (pull x z)=divergence (fun k w=>U k (pull x w)) z:=by
  have hk(k:N):adjoint (twoCoordinates k) (zeroCenter U (twoCoordinates k)) (pull x z)=
      adjoint k (fun w=>U k (pull x w)) z:=by
    change (pull x z) (twoCoordinates k)*U k (pull x z) -
      partialD (twoCoordinates k) (U k) (pull x z) =
      z k*U k (pull x z)-partialD k (fun w=>U k (pull x w)) z
    rw [pull_coord,composed_partial x z (U k) (h k) k]
  unfold divergence
  simp only [Fintype.sum_prod_type,Fintype.sum_option]
  have hCenter:∑i:ι,adjoint (none,i) (zeroCenter U (none,i)) (pull x z)=0:=by
    simp [zeroCenter,adjoint,partialD]
  rw [hCenter,zero_add]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  exact hk (j,i)

theorem scaled_zero (ρ:ℝ) (l:List J):scaledDerivatives ρ l (fun _:X=>0)=(fun _:X=>0):=by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    change (fun w=>ρ*partialD i (scaledDerivatives ρ l (fun _:X=>0)) w)=(fun _=>0)
    rw [ih]
    funext w
    simp [partialD]

/-- A full physical center/noise spatial derivative of the divergence
contains one exact deleted-slot projection per active noise slot. The
center derivative survives in the main jet but contributes no spurious
Gaussian projection. Gaussian measure is used only on the two noises. -/
theorem original_active_commutator (ρ:ℝ) (U:N→X→ℝ)
    (hU:∀ k,ContDiff ℝ ∞ (U k)) (x:E) (z:W)
    (n:ℕ) (d:Fin (n+1)→J):
    scaledDerivatives ρ (List.ofFn d) (fun p=>ρ*divergence (zeroCenter U) p) (pull x z)=
      ρ*divergence (fun k w=>scaledDerivatives ρ (List.ofFn d) (U k) (pull x w)) z+
      ρ^2*(∑ k:Fin (n+1),scaledDerivatives ρ (List.ofFn (Fin.removeNth k d))
        (zeroCenter U (d k)) (pull x z)):=by
  have h₀(k:J):ContDiff ℝ ∞ (zeroCenter U k):=by
    rcases k with ⟨j,i⟩
    cases j
    · exact contDiff_const
    · exact hU _
  have hE:(fun k=>scaledDerivatives ρ (List.ofFn d) (zeroCenter U k))=
    zeroCenter (fun k=>scaledDerivatives ρ (List.ofFn d) (U k)):=by
    funext k
    rcases k with ⟨j,i⟩
    cases j
    · exact scaled_zero ρ _
    · rfl
  rw [scaled_divergence_iterated_commutator _ h₀ ρ _,hE,projections_eq_deleted,List.sum_ofFn]
  simp only [Finset.sum_apply]
  rw [true_divergence_restriction x z _ (fun k=>
    (ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ (hU k)).differentiable (by simp) _)]
end
end ColdStartV13.SignedAngularActiveCommutator
#print axioms ColdStartV13.SignedAngularActiveCommutator.true_divergence_restriction
#print axioms ColdStartV13.SignedAngularActiveCommutator.original_active_commutator
end


