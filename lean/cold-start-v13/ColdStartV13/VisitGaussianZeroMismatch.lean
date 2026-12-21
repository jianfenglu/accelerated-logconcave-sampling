import ColdStartV13.VisitFreshFittedClock
import ColdStartV13.VisitInitialOutputMarkedEnergy
import ColdStartV13.GaussianSobolev
open scoped NNReal
set_option maxHeartbeats 600000
namespace ColdStartV13.VisitGaussianInitialMismatch
open Set Finset Filter MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.Quadrature
noncomputable section
variable {ι I Ω:Type} [Fintype ι] [Fintype I] [MeasurableSpace Ω]
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X"=>V ι

def rms (μ:Measure Ω) (f:Ω→E):ℝ:=(eLpNorm f 2 μ).toReal

theorem mem_linear (μ:Measure Ω) (c:I→ℝ) (f:I→Ω→E) (r g:Ω→E)
    (hf:∀i,MemLp (f i) 2 μ) (hr:MemLp r 2 μ) (eq:∀z,g z=r z+∑i,c i • f i z):MemLp g 2 μ:=by
  rw [funext eq]
  exact hr.add (memLp_finsetSum _ (fun i _=>(hf i).const_smul (c i)))

theorem linear_error (μ:Measure Ω) (c:I→ℝ) (f:I→Ω→E) (hf:∀i,MemLp (f i) 2 μ)
    (r g:Ω→E) (hr:MemLp r 2 μ) (hg:MemLp g 2 μ) (e:∀z,g z=r z+∑i,c i • f i z):
    rms μ g≤rms μ r+∑i,|c i| *rms μ (f i):=by
  let T:=fun i=>(hf i).toLp (f i)
  have he:hg.toLp g=hr.toLp r+∑ i,c i • T i:=by
    apply Lp.ext
    have hT:∀ᵐ z ∂μ,∀i,T i z=f i z:=ae_all_iff.mpr (fun i=>(hf i).coeFn_toLp)
    have hc:∀ᵐ z ∂μ,∀i,(c i • T i : Lp E 2 μ) z=c i • T i z:=ae_all_iff.mpr (fun i=>Lp.coeFn_smul _ _)
    filter_upwards [hg.coeFn_toLp,hr.coeFn_toLp,hT,hc,Lp.coeFn_add (hr.toLp r) (∑i,c i • T i),Lp.coeFn_fun_finsetSum univ (fun i=>c i • T i)] with z hz hzr hzt hzc hza hzs
    simp only [hz,hza,hzs,Pi.add_apply,hzc,hzt,hzr,e]
  rw [rms,←Lp.norm_toLp g hg,he]
  apply (norm_add_le _ _).trans
  rw [Lp.norm_toLp]
  apply add_le_add_right
  apply (norm_sum_le _ _).trans_eq
  simp only [norm_smul,Real.norm_eq_abs,T,Lp.norm_toLp,rms]

omit [NormedSpace ℝ E] in
theorem mono_lip (μ:Measure Ω) (L:ℝ≥0) (f g:Ω→E) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ)
    (h:∀z,‖f z‖≤L*‖g z‖):rms μ f≤L*rms μ g:=by
  have hN:‖hf.toLp f‖≤(L:ℝ)*‖hg.toLp g‖:=by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z h₁ h₂
    rw [h₁,h₂]; exact h z
  simpa only [rms,Lp.norm_toLp] using hN

theorem random_error (μ:Measure Ω) (A:I→I→ℝ) (l R:ℝ≥0) (e:ℝ) (he:0≤e) (hc:l*R<1)
    (ha:∀i,∑j,|A i j|≤(R:ℝ)) (D Q B:I→Ω→E)
    (hmD:∀i,MemLp (D i) 2 μ) (hmQ:∀j,MemLp (Q j) 2 μ) (hmB:∀j,MemLp (B j) 2 μ)
    (hD:∀i z,D i z=B i z+∑j,A i j • Q j z) (hQ:∀j z,‖Q j z‖≤l*‖D j z‖)
    (hB:∀i,rms μ (B i)≤e):∀i,rms μ (Q i)≤(l:ℝ)*(e/(1-l*R)):=by
  let M:=fun i=>rms μ (D i)
  have hp(i):0≤M i:=ENNReal.toReal_nonneg
  have HI(i):M i≤‖M‖:=by simpa only [Real.norm_eq_abs,abs_of_nonneg (hp i)] using norm_le_pi_norm M i
  have HQ(i):rms μ (Q i)≤(l:ℝ)*M i:=mono_lip μ l (Q i) (D i) (hmQ i) (hmD i) (hQ i)
  have H:‖M‖≤e+(R:ℝ)*((l:ℝ)*‖M‖):=by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i;rw [Real.norm_eq_abs,abs_of_nonneg (hp i)]
    apply (linear_error μ (A i) Q hmQ (B i) (D i) (hmB i) (hmD i) (hD i)).trans
    apply add_le_add (hB i)
    calc _≤∑ j,|A i j| *((l:ℝ)*‖M‖):=sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left ((HQ j).trans (mul_le_mul_of_nonneg_left (HI j) l.coe_nonneg)) (abs_nonneg _))
         _≤_:=by rw [←sum_mul];gcongr;exact ha i
  have hreal:(l:ℝ)*(R:ℝ)<1:=by exact_mod_cast hc
  have hM:‖M‖≤e/(1-(l:ℝ)*R):=by apply (le_div_iff₀ (by linarith)).2;nlinarith only [H]
  intro i;exact (HQ i).trans (mul_le_mul_of_nonneg_left ((HI i).trans hM) l.coe_nonneg)

variable {p:ℕ} {q L:ℝ}
def forceRef (F:Frame p q L X) (Y:Clock p→X→X) (j:Clock p) (z:X):X:=F.force (rootRadius p j) (Y j z)
def nodeError (F:Frame p q L X) (x:X) (Y:Clock p→X→X) (i:Clock p) (z:X):X:=
  (rootRight p x z i+∑j,rootMatrix p i j • forceRef F Y j z)-Y i z
def qdelta (F:Frame p q L X) (x:X) (Y:Clock p→X→X) (i:Clock p) (z:X):X:=
  F.force (rootRadius p i) (F.rootSolve x z i)-forceRef F Y i z

/-- Sharp actual native root-node sensitivity, with the Gaussian expectation
taken before maximum over nodes. Residual is that of inserting the original
exact nodal forces, not that of solving a surrogate table. -/
theorem root_node (F:Frame p q L X) (x:X) (Y:Clock p→X→X) (μ:Measure X) (e:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z=>F.rootSolve x z i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F x Y i) 2 μ) (mr:∀i,MemLp (nodeError F x Y i) 2 μ)
    (hres:∀i,rms μ (nodeError F x Y i)≤e):
    ∀i,rms μ (qdelta F x Y i)≤(F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.rootBound)):=by
  apply random_error μ (rootMatrix p) F.lip F.rootBound e he F.root_contract F.root_row _ _ _ md mq mr _ _ hres
  · intro i z
    conv_lhs => rw [F.rootSolve_eq x z i]
    unfold nodeError qdelta
    simp_rw [smul_sub,Finset.sum_sub_distrib];abel
  · intro j z
    exact (F.root_force_lip j).norm_sub_le _ _

/-- Both native initial readouts, one branch per manuscript consumer. -/
def readout (F:Frame p q L X) (t:ℝ) (x:X) (b:Bool) (z:X):X:=
 if b then deriv (fun u=>B F u x z) t else B F t x z
def readError (F:Frame p q L X) (Y:Clock p→X→X) (t:ℝ) (b:Bool) (S:X→X) (z:X):X:=
  ((if b then 0 else z)+∑j,weights p t b j • forceRef F Y j z)-S z

theorem readout_eq (F:Frame p q L X) (t:ℝ) (x:X) (Y:Clock p→X→X) (b:Bool) (S:X→X) (z:X):
    readout F t x b z-S z=readError F Y t b S z+∑j,weights p t b j • qdelta F x Y j z:=by
  cases b
  · change (z+∑j,initialWeight p (2*t) j • F.force (rootRadius p j) (F.rootSolve x z j))-S z=(z+∑j,initialWeight p (2*t) j • _)-S z+∑j,initialWeight p (2*t) j • _
    unfold qdelta
    simp_rw [smul_sub,sum_sub_distrib];abel
  · change deriv (fun u=>initialB F (identityReads p X) (2*u) (x,z)) t-S z=_
    rw [(initialB_time_derivative F x z t).deriv]
    unfold readError qdelta
    simp only [weights,ite_true,zero_add,smul_sub,sum_sub_distrib];abel

/-- Both of Mark's two initial comparison outputs with the sharp stability
constant. Only the unperturbed true-node quadrature errors are inputs. -/
theorem initial_mismatch (F:Frame p q L X) (x:X) (Y:Clock p→X→X) (μ:Measure X)
    (t:ℝ) (b:Bool) (S:X→X) (e ev:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z=>F.rootSolve x z i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F x Y i) 2 μ) (mr:∀i,MemLp (nodeError F x Y i) 2 μ)
    (mer:MemLp (readError F Y t b S) 2 μ)
    (hres:∀i,rms μ (nodeError F x Y i)≤e) (herr:rms μ (readError F Y t b S)≤ev):
    let G:=fun z=>readout F t x b z-S z
    MemLp G 2 μ ∧ rms μ G≤ev+(∑j,|weights p t b j|)*((F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.rootBound))):=by
  intro G
  let c:=weights p t b
  let Q:=qdelta F x Y
  let B:=readError F Y t b S
  have eq:G=fun z=>B z+∑j,c j • Q j z:=funext (readout_eq F t x Y b S)
  have hm:=mem_linear μ c Q B G mq mer (congrFun eq)
  have hc:=root_node F x Y μ e he md mq mr hres
  refine ⟨hm,(linear_error μ c Q mq B G mer hm (congrFun eq)).trans ?_⟩
  apply add_le_add herr
  rw [sum_mul]
  apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
end
end ColdStartV13.VisitGaussianInitialMismatch
#print axioms ColdStartV13.VisitGaussianInitialMismatch.root_node
#print axioms ColdStartV13.VisitGaussianInitialMismatch.readout_eq


namespace ColdStartV13.VisitGaussianLocalMismatch
open Set Finset Filter MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitController ColdStartV13.VisitCoefficients ColdStartV13.LocalResidualNodes
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitGaussianInitialMismatch
noncomputable section
variable {d p:ℕ} {q L r:ℝ}
local notation "X"=>V (Fin d)
local notation "Ω"=>X×X

def forceRef (F:Frame p q L X) (Y:Cube p→Ω→X) (j:Cube p) (z:Ω):X:=
  F.force (r*scale p (q^2) L j) (Y j z)
def nodeError (F:Frame p q L X) (x:X) (Y:Cube p→Ω→X) (j:Cube p) (z:Ω):X:=
  (localRight p q L r x z.1 z.2 j+∑i,localMatrix p q L r j i • forceRef (r:=r) F Y i z)-Y j z
def qdelta (F:Frame p q L X) (hr:0<r) (hr1:r≤1) (x:X) (Y:Cube p→Ω→X) (j:Cube p) (z:Ω):X:=
  actualForce F hr hr1 (x,z) j-forceRef (r:=r) F Y j z
/-- Exact two-port terminal C and G-velocity weights for the native table. -/
def weights (p:ℕ) (q L r u:ℝ) : Bool→Cube p→ℝ
  | false=>thetaW p r (1/2) (q^2) L u 1 (1/2)
  | true=>fun i=>(1/2:ℝ)*gRate p u i
def readout (F:Frame p q L X) (hr:0<r) (hr1:r≤1) (b:Bool) (u:ℝ) (x:X) (z:Ω):X:=
  if b then deriv (fun t=>clock true true F hr hr1 x t z) u else clock false true F hr hr1 x u z
def readError (F:Frame p q L X) (Y:Cube p→Ω→X) (u:ℝ) (b:Bool) (S:Ω→X) (z:Ω):X:=
  ((if b then 0 else z.1)+∑j,weights p q L r u b j • forceRef (r:=r) F Y j z)-S z

theorem readout_eq (F:Frame p q L X) (hr:0<r) (hr1:r≤1) (x:X) (Y:Cube p→Ω→X)
    (u:ℝ) (b:Bool) (S:Ω→X) (z:Ω):
    readout F hr hr1 b u x z-S z=readError (r:=r) F Y u b S z+∑j,weights p q L r u b j • qdelta F hr hr1 x Y j z:=by
  cases b
  · change (z.1+∑j,thetaW p r (1/2) (q^2) L u 1 (1/2) j • actualForce F hr hr1 (x,z) j)-S z=_
    unfold readError qdelta
    simp only [Bool.false_eq_true,ite_false,weights,smul_sub,sum_sub_distrib];abel
  · change deriv (fun t=>fittedG F hr hr1 t (x,z)) u-S z=_
    rw [(fittedG_hasDerivAt F hr hr1 u (x,z)).deriv,smul_sum]
    unfold readError qdelta
    simp only [ite_true,zero_add,weights,smul_sub,sum_sub_distrib,smul_smul];abel

theorem local_node (F:Frame p q L X) (hr:0<r) (hr1:r≤1) (x:X) (Y:Cube p→Ω→X)
    (μ:Measure Ω) (e:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z:Ω=>F.localSolve r hr hr1 x z.1 z.2 i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F hr hr1 x Y i) 2 μ) (mr:∀i,MemLp (nodeError (r:=r) F x Y i) 2 μ)
    (hres:∀i,rms μ (nodeError (r:=r) F x Y i)≤e):
    ∀i,rms μ (qdelta F hr hr1 x Y i)≤(F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.localBound)):=by
  apply random_error μ (localMatrix p q L r) F.lip F.localBound e he F.local_contract (F.local_row r hr hr1) _ _ _ md mq mr _ _ hres
  · intro i z
    conv_lhs => rw [F.localSolve_eq r hr hr1 x z.1 z.2 i]
    unfold nodeError qdelta actualForce
    simp_rw [smul_sub,Finset.sum_sub_distrib];abel
  · intro j z
    exact (F.local_force_lip hr hr1 j).norm_sub_le _ _

theorem local_mismatch (F:Frame p q L X) (hr:0<r) (hr1:r≤1) (x:X) (Y:Cube p→Ω→X)
    (μ:Measure Ω) (u:ℝ) (b:Bool) (S:Ω→X) (e ev:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z:Ω=>F.localSolve r hr hr1 x z.1 z.2 i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F hr hr1 x Y i) 2 μ) (mr:∀i,MemLp (nodeError (r:=r) F x Y i) 2 μ)
    (mer:MemLp (readError (r:=r) F Y u b S) 2 μ)
    (hres:∀i,rms μ (nodeError (r:=r) F x Y i)≤e) (herr:rms μ (readError (r:=r) F Y u b S)≤ev):
    let G:=fun z=>readout F hr hr1 b u x z-S z
    MemLp G 2 μ ∧ rms μ G≤ev+(∑j,|weights p q L r u b j|)*((F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.localBound))):=by
  intro G
  let c:=weights p q L r u b
  let Q:=qdelta F hr hr1 x Y
  let B:=readError (r:=r) F Y u b S
  have eq:G=fun z=>B z+∑j,c j • Q j z:=funext (readout_eq F hr hr1 x Y u b S)
  have hm:=mem_linear μ c Q B G mq mer (congrFun eq)
  have hc:=local_node F hr hr1 x Y μ e he md mq mr hres
  refine ⟨hm,(linear_error μ c Q mq B G mer hm (congrFun eq)).trans ?_⟩
  apply add_le_add herr
  rw [sum_mul]
  apply sum_le_sum;intro j _
  exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
end
end ColdStartV13.VisitGaussianLocalMismatch
#print axioms ColdStartV13.VisitGaussianLocalMismatch.local_mismatch
