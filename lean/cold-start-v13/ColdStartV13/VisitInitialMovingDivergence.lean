import ColdStartV13.VisitInitialLieForce
import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! Commutation of material transport with the weighted spatial divergence
for the scalar root law; a local differential identity, without boundary
integrals or assumed high-order moment estimates. -/
namespace ColdStartV13.VisitInitialMovingDivergence
open Set Filter Finset
open ColdStartV13.GaussianSobolev
open scoped ContDiff Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E

def vec (b : P→E) (p:P) : P := (1,b p)
def di (i:ι) (f:P→ℝ) (p:P) : ℝ := fderiv ℝ f p (0,basisDir i)
def mat (b:P→E) (f:P→ℝ) (p:P) : ℝ := fderiv ℝ f p (vec b p)
def adj (S:ι→P→ℝ) (u:ι→P→ℝ) (p:P) : ℝ :=
  ∑ i, (S i p*u i p-di i (u i) p)
def commField (b:P→E) (u:ι→P→ℝ) (i:ι) (p:P) : ℝ :=
  mat b (u i) p - ∑ j, (di j (fun x=>b x i) p)*(u j p)

private theorem d_coord (b:P→E) {p:P} (hb:DifferentiableAt ℝ b p) (i j:ι) :
    di i (fun x=>b x j) p = (fderiv ℝ b p (0,basisDir i)) j := by
  let T : E→L[ℝ]ℝ := EuclideanSpace.proj j
  change fderiv ℝ (T ∘ b) p (0,basisDir i) = T _
  exact congrArg (fun A : P→L[ℝ]ℝ => A (0,basisDir i))
    ((T.hasFDerivAt.comp p hb.hasFDerivAt).fderiv)

private theorem deriv_slot (b:P→E) (f:P→ℝ) {p:P} (hb:DifferentiableAt ℝ b p)
    (hf:ContDiffAt ℝ 2 f p) (i:ι) :
    mat b (di i f) p = di i (mat b f) p -
      ∑ j,di i (fun x=>b x j) p * di j f p := by
  let w : P := (0,basisDir i)
  have hV : HasFDerivAt (vec b) ((0:P→L[ℝ]ℝ).prod (fderiv ℝ b p)) p :=
    (hasFDerivAt_const (1:ℝ) p).prodMk hb.hasFDerivAt
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hu := (hd.hasFDerivAt.clm_apply hV).fderiv
  have hsym := hf.isSymmSndFDerivAt (by simp) (vec b p) w
  let A := fderiv ℝ f p
  have hdi : mat b (di i f) p = fderiv ℝ (fderiv ℝ f) p (vec b p) w :=
    congrArg (fun B : P→L[ℝ]ℝ => B (vec b p))
      (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hd.hasFDerivAt).fderiv)
  have hdecomp (y:E) : A (0,y) = ∑ j, y j * di j f p := by
    let b₀ := EuclideanSpace.basisFun ι ℝ
    have e : y=∑ j,y j • basisDir j := by
      simpa [b₀,basisDir,EuclideanSpace.basisFun_apply] using (b₀.sum_repr y).symm
    let C := A.comp (ContinuousLinearMap.inr ℝ ℝ E)
    change C y = _
    conv_lhs => rw [e,map_sum]
    simp only [map_smul,smul_eq_mul,C,ContinuousLinearMap.comp_apply]
    rfl
  rw [hdi,hsym]
  change _ = fderiv ℝ (fun x => fderiv ℝ f x (vec b x)) p w - _
  rw [hu]
  change _ = (A (0,fderiv ℝ b p w)+fderiv ℝ (fderiv ℝ f) p w (vec b p)) - _
  simp_rw [d_coord b hb]
  rw [hdecomp]
  ring

omit [DecidableEq ι] in
/-- Pure algebraic closure after the differential product rules, including
the only cancellation of the two generally different traced index orders. -/
private theorem trace_comm_arith (s u ms mu ddiv : ι→ℝ) (du db ddb : ι→ι→ℝ)
    (hS : ∀ i, ms i = ∑ j, (ddb j i - s j * db j i)) :
    (∑ i, (ms i*u i + s i*mu i - (ddiv i-∑ j,db j i*du i j))) =
    ∑ i,(s i*(mu i-∑ j,db i j*u j) -
      (ddiv i-∑ j,(ddb i j*u j+db i j*du j i))) := by
  simp only [hS,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_mul,mul_sub]
  have h1 : (∑ i,∑ j,ddb j i * u i) = ∑ i,∑ j,ddb i j*u j := Finset.sum_comm
  have h2 : (∑ i,∑ j,s j*db j i*u i) = ∑ i,∑ j,s i*(db i j*u j) := by
    rw [Finset.sum_comm]; simp only [mul_assoc]
  have h3 : (∑ i,∑ j,db j i*du i j) = ∑ i,∑ j,db i j*du j i := Finset.sum_comm
  rw [h1,h2,h3]
  ring
omit [DecidableEq ι] in
private theorem dir_mul (a c:P→ℝ) {p:P} (ha:DifferentiableAt ℝ a p) (hc:DifferentiableAt ℝ c p) (w:P) :
    fderiv ℝ (fun q=>a q*c q) p w = fderiv ℝ a p w*c p + a p * fderiv ℝ c p w := by
  rw [fderiv_fun_mul ha hc]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1500000 in
/-- A material derivative of the actual moving adjoint is another adjoint,
with just one Jacobian correction. The displayed score-evolution identity
is separated so the next specialization can insert the physical Gibbs
force and its checked Burgers identity at the same point. -/
theorem moving_divergence_comm (b:P→E) (S u:ι→P→ℝ) (p:P)
    (hb:ContDiffAt ℝ 2 b p) (hS:∀ i,DifferentiableAt ℝ (S i) p) (hu:∀ i,ContDiffAt ℝ 2 (u i) p)
    (hscore:∀ i,mat b (S i) p = ∑ j, (di j (di i (fun q=>b q j)) p - S j p*di i (fun q=>b q j) p)) :
    mat b (adj S u) p = adj S (commField b u) p := by
  classical
  have hbd := hb.differentiableAt (by norm_num)
  have hud (i:ι) := (hu i).differentiableAt (by norm_num)
  have hbc (i:ι) : ContDiffAt ℝ 2 (fun q=>b q i) p :=
    (EuclideanSpace.proj i : E→L[ℝ]ℝ).contDiff.contDiffAt.comp p hb
  have hdi {f:P→ℝ} (hf:ContDiffAt ℝ 2 f p) (i:ι) : DifferentiableAt ℝ (di i f) p := by
    let T := ContinuousLinearMap.apply ℝ ℝ ((0,basisDir i):P)
    have h := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    exact T.differentiableAt.comp p h
  have hmd (i:ι) : DifferentiableAt ℝ (mat b (u i)) p :=
    (((hu i).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      ((differentiableAt_const (1:ℝ)).prodMk hbd)
  have hL (i:ι) :
      fderiv ℝ (fun q=>S i q*u i q - di i (u i) q) p (vec b p) =
      mat b (S i) p*u i p + S i p*mat b (u i) p -
        (di i (mat b (u i)) p - ∑ j,di i (fun q=>b q j) p *di j (u i) p) := by
    have hmul : DifferentiableAt ℝ (fun q=>S i q*u i q) p := (hS i).mul (hud i)
    rw [fderiv_fun_sub hmul (hdi (hu i) i),sub_apply,dir_mul _ _ (hS i) (hud i)]
    exact congrArg (fun x=>mat b (S i) p*u i p+S i p*mat b (u i) p-x) (deriv_slot b _ hbd (hu i) i)
  have hR (i:ι) :
      di i (commField b u i) p = di i (mat b (u i)) p -
        ∑ j,(di i (di j (fun q=>b q i)) p * u j p + di j (fun q=>b q i) p *di i (u j) p) := by
    have hc (j:ι) : DifferentiableAt ℝ (fun q=>di j (fun t=>b t i) q*u j q) p := (hdi (hbc i) j).mul (hud j)
    change fderiv ℝ (fun q=>mat b (u i) q-∑ j,(di j (fun t=>b t i) q)*(u j q)) p (0,basisDir i) = _
    rw [fderiv_fun_sub (hmd i) (DifferentiableAt.fun_sum (u:=Finset.univ) (fun j _=>hc j)),sub_apply,
      fderiv_fun_sum (u:=Finset.univ) (fun j _=>hc j),_root_.sum_apply]
    simp_rw [dir_mul _ _ (hdi (hbc i) _) (hud _)]
    rfl
  change fderiv ℝ (fun q=>∑ i,(S i q*u i q-di i (u i) q)) p (vec b p) = _
  have hterm (i:ι) : DifferentiableAt ℝ (fun q=>S i q*u i q-di i (u i) q) p := ((hS i).mul (hud i)).sub (hdi (hu i) i)
  rw [fderiv_fun_sum (u:=Finset.univ) (fun i _=>hterm i),_root_.sum_apply]
  simp_rw [hL]
  unfold adj
  simp_rw [hR]
  exact trace_comm_arith (fun i=>S i p) (fun i=>u i p) (fun i=>mat b (S i) p)
    (fun i=>mat b (u i) p) (fun i=>di i (mat b (u i)) p)
    (fun i j=>di j (u i) p) (fun i j=>di j (fun q=>b q i) p)
    (fun i j=>di i (di j (fun q=>b q i)) p) hscore


/-- For a true transported log density it suffices to prove the scalar
continuity equation locally. No score-evolution hypothesis remains. -/
theorem moving_divergence_of_continuity (b:P→E) (V:P→ℝ) (u:ι→P→ℝ) (p:P)
    (hb:ContDiffAt ℝ 2 b p) (hV:ContDiffAt ℝ 2 V p) (hu:∀ i, ContDiffAt ℝ 2 (u i) p)
    (hcont : mat b V =ᶠ[𝓝 p] fun x => ∑ j,di j (fun q=>b q j) x) :
    mat b (adj (fun i=>di i V) u) p = adj (fun i=>di i V) (commField b u) p := by
  classical
  have hbd := hb.differentiableAt (by norm_num)
  have hbc (i:ι) : ContDiffAt ℝ 2 (fun q=>b q i) p :=
    (EuclideanSpace.proj i : E→L[ℝ]ℝ).contDiff.contDiffAt.comp p hb
  have hd {f:P→ℝ} (hf:ContDiffAt ℝ 2 f p) (i:ι) : DifferentiableAt ℝ (di i f) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,basisDir i):P)).differentiableAt.comp p
      ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  apply moving_divergence_comm b _ u p hb (hd hV) hu
  intro i
  rw [deriv_slot b V hbd hV i]
  have hmix {f:P→ℝ} (hf:ContDiffAt ℝ 2 f p) (j k:ι) :
      di j (di k f) p = di k (di j f) p := by
    have hf' := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    have he (k j:ι) : di j (di k f) p = (fderiv ℝ (fderiv ℝ f) p) (0,basisDir j) (0,basisDir k) :=
      congrArg (fun A : P→L[ℝ]ℝ => A (0,basisDir j))
        (((ContinuousLinearMap.apply ℝ ℝ ((0,basisDir k):P)).hasFDerivAt.comp p hf'.hasFDerivAt).fderiv)
    rw [he,he]
    exact hf.isSymmSndFDerivAt (by simp) _ _
  have hsum : di i (mat b V) p = ∑ j,di j (di i (fun q=>b q j)) p := by
    change fderiv ℝ (mat b V) p (0,basisDir i) = _
    rw [hcont.fderiv_eq,fderiv_fun_sum (u:=univ) (fun j _=>hd (hbc j) j),_root_.sum_apply]
    exact sum_congr rfl (fun j _=>hmix (hbc j) i j)
  rw [hsum,sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun j _=>mul_comm _ _)

end
end ColdStartV13.VisitInitialMovingDivergence
