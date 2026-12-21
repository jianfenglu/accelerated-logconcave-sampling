import ColdStartV13.VisitTerminalObservedImpulseEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Bounds
namespace ColdStartV13.VisitTerminalSignedNativeNumerator
open Set Real Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalFiniteMarginalJets
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackBoundedJetLinear
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
variable {X E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup E][NormedSpace ℝ E]

/-- Polynomial ratios refer to the true positive density, not to a Gaussian lower
bound. In particular a signed marked numerator does not have to be positive. -/
def Relative (f:X→E)(p:X→ℝ) : Prop :=
  ∀n:ℕ,∃C≥0,∃m:ℕ,∀x,‖iteratedFDeriv ℝ n f x‖≤C*(1+‖x‖)^m*p x

theorem smul {f:X→E}{g p q:X→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (hp:∀x,0≤p x)(hq:∀x,0≤q x)(hF:Relative f p)(hG:Relative g q):
    Relative (fun x=>g x • f x) (fun x=>p x*q x):=by
  classical
  choose D hD a hA using hF
  choose B hB b hB' using hG
  intro n
  let I:=Finset.range (n+1)
  let s:=∑i∈I,(b i+a (n-i))
  let K:=∑i∈I,(n.choose i:ℝ)*B i*D (n-i)
  have hK:0≤K:=Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (by positivity) (hB i)) (hD (n-i)))
  refine ⟨K,hK,s,?_⟩
  intro x
  have hX:1≤1+‖x‖:=by linarith [norm_nonneg x]
  refine (norm_iteratedFDeriv_smul_le (𝕜:=ℝ) hg hf x (n:=n) (by simp)).trans ?_
  calc
    _ ≤∑i∈I,(n.choose i:ℝ)*(B i*(1+‖x‖)^(b i)*q x)*(D (n-i)*(1+‖x‖)^(a (n-i))*p x):=by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB' i x) (by positivity)) (hA (n-i) x)
        (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity [hB i]) (hq x)))
    _ ≤∑i∈I,((n.choose i:ℝ)*B i*D (n-i))*((1+‖x‖)^s*(p x*q x)):=by
      apply Finset.sum_le_sum
      intro i hi
      rw [show (n.choose i:ℝ)*(B i*(1+‖x‖)^(b i)*q x)*(D (n-i)*(1+‖x‖)^(a (n-i))*p x)=
        ((n.choose i:ℝ)*B i*D (n-i))*((1+‖x‖)^(b i+a (n-i))*(p x*q x)) by rw [pow_add];ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hX (Finset.single_le_sum (s:=I) (f:=fun l=>b l+a (n-l)) (fun l _=>Nat.zero_le _) hi))
        (mul_nonneg (hp x) (hq x))) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (hD (n-i)))
    _ = _:=by rw [←Finset.sum_mul];dsimp only [K];ring

theorem add {f g:X→E}{p:X→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (hp:∀x,0≤p x)(hF:Relative f p)(hG:Relative g p):Relative (f+g) p:=by
  intro n
  obtain ⟨A,hA,a,ha⟩:=hF n
  obtain ⟨B,hB,b,hb⟩:=hG n
  refine ⟨A+B,by linarith,a+b,?_⟩
  intro x
  have hX:1≤1+‖x‖:=by linarith [norm_nonneg x]
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)),add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((ha x).trans ?_) ((hb x).trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hA) (hp x)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hB) (hp x)

theorem linear_relative (L:X→L[ℝ]ℝ):Relative L (fun _=>1):=by
  intro n
  obtain ⟨C,hC,hB⟩:=linear L n
  refine ⟨C+‖L‖,by linarith [norm_nonneg L],1,?_⟩
  intro x
  by_cases hn:n=0
  · subst n;rw [norm_iteratedFDeriv_zero,pow_one,mul_one]
    exact (L.le_opNorm x).trans (mul_le_mul (by linarith) (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) (by linarith [norm_nonneg L]))
  · have H:=hB n (by omega) le_rfl x
    rw [pow_one,mul_one]
    exact (H.trans (le_add_of_nonneg_right (norm_nonneg L))).trans
      (le_mul_of_one_le_right (by linarith [norm_nonneg L]) (by linarith [norm_nonneg x]))

/-- The unnormalized original Gaussian-relative directional mark: no quotient to
differentiate before averaging, since density times score is Dp(v)+linear*p. -/
theorem raw_direction (p:X→ℝ)(hp:ContDiff ℝ ∞ p)(hpos:∀x,0<p x)(hR:Relative p p)
    (v:X)(L:X→L[ℝ]ℝ):
    let G:=fun x=>p x*(fderiv ℝ (log ∘ p) x v+L x)
    ContDiff ℝ ∞ G ∧ Relative G p:=by
  intro G
  let P: (X→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ v
  let M:=P ∘ fderiv ℝ p
  let N:=fun x=>p x*(L x)
  have hdp:ContDiff ℝ ∞ (fderiv ℝ p):=hp.fderiv_right (by simp)
  have hm:ContDiff ℝ ∞ M:=P.contDiff.comp hdp
  have hn:ContDiff ℝ ∞ N:=hp.mul L.contDiff
  have hM:Relative M p:=by
    intro n
    obtain ⟨D,hD,k,hR'⟩:=hR (n+1)
    refine ⟨‖P‖*D,mul_nonneg (show 0≤‖P‖ from norm_nonneg P) hD,k,?_⟩
    intro x
    rw [show M=P ∘ fderiv ℝ p from rfl,P.iteratedFDeriv_comp_left (x:=x) hdp.contDiffAt (by simp)]
    refine (P.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_left (hR' x) (norm_nonneg P)).trans_eq (by ring)
  have hN:Relative N p:=by
    have H:=smul L.contDiff hp (fun _=>by norm_num) (fun x=>(hpos x).le) (linear_relative L) hR
    simpa only [smul_eq_mul,one_mul,N] using H
  have hEq:G=M+N:=by
    funext x
    have hp1:ContDiff ℝ 1 p:=hp.of_le (by simp)
    have hlog:=((hp1.differentiable_one x).hasFDerivAt.log (hpos x).ne').fderiv
    change p x*(fderiv ℝ (log ∘ p) x v+L x)=fderiv ℝ p x v+p x*L x
    rw [show fderiv ℝ (log ∘ p) x=fderiv ℝ (fun y=>log (p y)) x from rfl,hlog]
    simp only [smul_apply,smul_eq_mul]
    field_simp [(hpos x).ne']
  rw [hEq]
  exact ⟨hm.add hn,VisitTerminalSignedNativeNumerator.add (f:=M) (g:=N) hm hn (fun x=>(hpos x).le) hM hN⟩
end
end ColdStartV13.VisitTerminalSignedNativeNumerator
#print axioms ColdStartV13.VisitTerminalSignedNativeNumerator.raw_direction
