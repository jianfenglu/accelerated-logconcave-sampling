import ColdStartV13.V13SignedAngularMarks

open Filter Function Set
open scoped Topology ContDiff

open ColdStartV13.SignedAngularChart
namespace ColdStartV13.SignedAngularJointSeeds
noncomputable section

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [CompleteSpace E]

variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "Path" => C(Ω,E)
local notation "KOp" => Path →L[ℝ] Path

private def jointPack : (C(Ω,ℝ) × Path) →L[ℝ] C(Ω,ℝ × E) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.prodMk p.2
      map_add' := fun _ _ => ContinuousMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => ContinuousMap.ext (fun _ => rfl) }
    1 (fun p => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr (fun s =>
        max_le ((p.1.norm_coe_le_norm s).trans (le_max_left ..))
          ((p.2.norm_coe_le_norm s).trans (le_max_right ..))))

omit [CompactSpace Ω] in
private theorem jointRadPos {t θ : ℝ} (hdisk : t^2+θ^2<1)
    (h v : C(Ω,ℝ)) (hh : ∀ u, |h u| ≤ 1) (hv : ∀ u, |v u| ≤ 1) (u : Ω) :
    0 < radicand t θ h v u := by
  have hh₂ : (h u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hh u)).1,(abs_le.mp (hh u)).2]
  have hv₂ : (v u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hv u)).1,(abs_le.mp (hv u)).2]
  simp only [radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hh₂ (sq_nonneg t),
    mul_le_mul_of_nonneg_left hv₂ (sq_nonneg θ)]


set_option maxHeartbeats 650000 in
theorem joint_rows
    (n : ℕ) (hn : n ≠ 0)
    (G : ℝ×E→E) (hG : ContDiffOn ℝ n G (Ioi 0 ×ˢ univ))
    {r t ψ : ℝ} (hr : 0<r)
    (h v : C(Ω,ℝ)) (hh : ∀ u, |h u| ≤ 1) (hv : ∀ u, |v u| ≤ 1)
    (H V : KOp) (d₀ d₁ : X →L[ℝ] Path) {a L : NNReal}
    (hLip : ∀ s, 0<s → s≤r → LipschitzWith a (fun y => G (s,y)))
    (hBound : ∀ z, t^2 + (signedAngle ψ z)^2 < 1 →
      ‖H + (signedAngle ψ z)^2 • V‖₊ ≤ L) (hsmall : L*a<1) :
    ∃ Y Qs : ℝ×X → Path,
      (∀ p, t^2+(signedAngle ψ p.1)^2<1 →
        ContDiffAt ℝ n Y p ∧ ContDiffAt ℝ n Qs p) ∧
      ∀ p, t^2+(signedAngle ψ p.1)^2<1 →
        Y p=d₀ p.2+signedAngle ψ p.1 • d₁ p.2+(H+(signedAngle ψ p.1)^2 • V) (Qs p) ∧
        ∀u, Qs p u=G (r*Real.sqrt (radicand t (signedAngle ψ p.1) h v u),Y p u) := by
  let I : Set ℝ := {z | t^2 + (signedAngle ψ z)^2 < 1}
  let pfun := fun (z : ℝ) (y : Path) (u : Ω) =>
    (r * Real.sqrt (radicand t (signedAngle ψ z) h v u),y u)
  have hP (z : ℝ) (hz : z ∈ I) (y : Path) :
      ∀ u, pfun z y u ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
    fun u => ⟨mul_pos hr (Real.sqrt_pos.mpr (jointRadPos hz h v hh hv u)),mem_univ _⟩
  have hCont (z : ℝ) (hz : z ∈ I) (y : Path) : Continuous (fun u => G (pfun z y u)) := by
    have hp : Continuous (pfun z y) :=
      (continuous_const.mul (radicand t (signedAngle ψ z) h v).continuous.sqrt).prodMk y.continuous
    rw [← continuousOn_univ]
    exact hG.continuousOn.comp hp.continuousOn (fun u _ => hP z hz y u)
  let Q : ℝ × Path → Path := fun p => if hz : p.1 ∈ I then
    ⟨fun u => G (pfun p.1 p.2 u), hCont p.1 hz p.2⟩ else 0
  have hQ (z : ℝ) (hz : z ∈ I) (y : Path) (u : Ω) : Q (z,y) u = G (pfun z y u) := by
    simp only [Q,dite_eq_left hz,ContinuousMap.coe_mk]
  have hQLip (z : ℝ) (hz : z ∈ I) : LipschitzWith a (fun y => Q (z,y)) := by
    refine LipschitzWith.of_dist_le_mul (fun y w => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro u
    simp only [ContinuousMap.sub_apply]
    rw [hQ z hz,hQ z hz]
    have harg : radicand t (signedAngle ψ z) h v u ≤ 1 := by
      simp only [radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
        ContinuousMap.pow_apply,ContinuousMap.smul_apply]
      nlinarith [sq_nonneg (t • h u),sq_nonneg (signedAngle ψ z • v u)]
    have hw : (pfun z y u).1 ≤ r :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr harg) hr.le).trans_eq (mul_one r)
    exact ((hLip (pfun z y u).1 (hP z hz y u).1 hw).norm_sub_le (y u) (w u)).trans
      (mul_le_mul_of_nonneg_left ((y-w).norm_coe_le_norm u) a.coe_nonneg)
  let A : ℝ → KOp := fun z => H + (signedAngle ψ z)^2 • V
  let B := fun (p:ℝ×X) (y:Path)=>d₀ p.2+signedAngle ψ p.1 • d₁ p.2 + A p.1 (Q (p.1,y))
  have hC(p:ℝ×X)(hp:p.1∈I):ContractingWith (L*a) (B p):=by
    refine ⟨hsmall,LipschitzWith.of_dist_le_mul fun y w=>?_⟩
    have hA : LipschitzWith L (A p.1) := (A p.1).lipschitzWith.weaken (hBound p.1 hp)
    dsimp only [B]
    rw [dist_add_left]
    exact (hA.comp (hQLip p.1 hp)).dist_le_mul y w
  let Y:=fun p:ℝ×X=>if hI:p.1∈I then ContractingWith.fixedPoint _ (hC p hI) else 0
  have he(p:ℝ×X)(hp:p.1∈I): B p (Y p)=Y p:=by
    simp only [Y,dite_eq_left hp]; exact (hC p hp).fixedPoint_isFixedPt.eq
  refine ⟨Y,fun p=>Q (p.1,Y p),?_,fun p hp=>⟨(he p hp).symm,hQ _ hp _⟩⟩
  intro p₀ hp₀
  let z₀:=p₀.1
  let y₀:=Y p₀
  have hI:∀ᶠ z in 𝓝 z₀,z∈I:=by
    have hh:Continuous (fun z=>t^2+(signedAngle ψ z)^2):=by unfold signedAngle;fun_prop
    exact hh.continuousAt.eventually_lt continuousAt_const hp₀
  let R := fun z => radicand t (signedAngle ψ z) h v
  let P : ℝ×Path → C(Ω,ℝ×E) := fun p => jointPack (R p.1,p.2)
  have hR : ContDiff ℝ n R := by unfold R radicand signedAngle; fun_prop
  have hP : ContDiff ℝ n P := by
    have hk : ContDiff ℝ n (jointPack : (C(Ω,ℝ) × Path) →L[ℝ] C(Ω,ℝ × E)) :=
      ContinuousLinearMap.contDiff _
    exact hk.comp ((hR.comp contDiff_fst).prodMk contDiff_snd)
  let m := 1 - t^2 - (signedAngle ψ z₀)^2
  have hm : 0 < m := by dsimp [m]; linarith
  have hmP (u : Ω) : m ≤ (P (z₀,y₀) u).1 := by
    have hh₂ : (h u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hh u)).1,(abs_le.mp (hh u)).2]
    have hv₂ : (v u)^2 ≤ 1 := by nlinarith [(abs_le.mp (hv u)).1,(abs_le.mp (hv u)).2]
    change m ≤ R z₀ u
    simp only [R,radicand,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_pow]
    dsimp [m]
    nlinarith [mul_le_mul_of_nonneg_left hh₂ (sq_nonneg t),
      mul_le_mul_of_nonneg_left hv₂ (sq_nonneg (signedAngle ψ z₀))]
  let F := fun p : ℝ × E => G (r * Real.sqrt p.1,p.2)
  have hF : ContDiffOn ℝ n F (Ioi 0 ×ˢ (univ : Set E)) := by
    apply hG.comp
    · have hp : ContDiffOn ℝ n (@Prod.fst ℝ E) (Ioi 0 ×ˢ (univ : Set E)) :=
          contDiff_fst.contDiffOn
      have hsqrt := hp.sqrt (fun p hmem => (show 0 < p.1 from hmem.1).ne')
      exact (contDiffOn_const.mul hsqrt).prodMk contDiff_snd.contDiffOn
    · exact fun p hp => ⟨mul_pos hr (Real.sqrt_pos.mpr hp.1),mem_univ _⟩
  have hQ' : ∀ᶠ p in 𝓝 (z₀,y₀), ∀ u, Q p u = F (P p u) := by
    filter_upwards [continuous_fst.continuousAt.eventually hI] with p hp
    exact hQ _ hp p.2
  have hQC := AngularPositivePaths.positive_path_contDiffAt n hF hP.contDiffAt hm hmP hQ'
  let B' := Function.uncurry B
  let π:=fun q:(ℝ×X)×Path=>(q.1.1,q.2)
  let θ:=fun q:(ℝ×X)×Path=>signedAngle ψ q.1.1
  have hθ : ContDiff ℝ n θ:=by unfold θ signedAngle; fun_prop
  have hK:ContDiff ℝ n (fun q:(ℝ×X)×Path=>A q.1.1):=by unfold A signedAngle;fun_prop
  have hpar:ContDiff ℝ n (fun q:(ℝ×X)×Path=>q.1.2):=contDiff_snd.comp contDiff_fst
  have hMap:ContDiff ℝ n π:=(contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hGQ:=hQC.comp (p₀,y₀) hMap.contDiffAt
  have hB:ContDiffAt ℝ n B' (p₀,y₀):=
    ((d₀.contDiff.comp hpar).contDiffAt.add (hθ.contDiffAt.smul (d₁.contDiff.comp hpar).contDiffAt)).add
      (hK.contDiffAt.clm_apply hGQ)
  have hip:∀ᶠ (p:ℝ×X) in 𝓝 p₀,p.1∈I:=continuous_fst.continuousAt.eventually hI
  have hY:ContDiffAt ℝ n Y p₀:=AngularLocalIFT.local_exact_branch_contDiffAt (F:=B') (by exact_mod_cast hn)
    (hip.mono fun p h=>hC p h) (hip.mono fun p h=>he p h) hB
  refine ⟨hY,?_⟩
  let σ:=fun p:ℝ×X=>(p.1,Y p)
  have hs:ContDiffAt ℝ n σ p₀:=contDiffAt_fst.prodMk hY
  have hQC':ContDiffAt ℝ n Q (σ p₀):=hQC
  exact hQC'.comp p₀ hs
end
end ColdStartV13.SignedAngularJointSeeds
#print axioms ColdStartV13.SignedAngularJointSeeds.joint_rows


open Set Filter Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularChart
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.RegSpaceGainAffineBudget
open scoped ContDiff Topology


open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularMarks
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.SignedAngularJointSeeds
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,V ι)

/-- Actual signed-angle/seed joint regularity: seed components are the very
center/horizontal/vertical blocks used by the implicit ordered force system. -/
theorem actual_joint_paths {F : V ι→ℝ} {a : NNReal} {r t ψ : ℝ}
    (n:ℕ) (hn:n≠0) (hr:0<r) (hr1:r≤1) (hsmall:(a:ℝ)*3≤1/8)
    (hG:ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Set.Ioi (0:ℝ) ×ˢ (univ:Set (V ι))))
    (hForce:∀ q,0<q→q≤r→LipschitzWith a (posteriorForce F q)) :
    ∃ Y Q:ℝ×X→Path, (∀ p,t^2+(signedAngle ψ p.1)^2<1 →
      ContDiffAt ℝ n Y p ∧ ContDiffAt ℝ n Q p) ∧
      ∀ p,t^2+(signedAngle ψ p.1)^2<1 →
        Y p=affine r t (signedAngle ψ p.1) p.2+kernel r t ψ p.1 (Q p) ∧
        ∀ u,Q p u=posteriorForce F (width r t (signedAngle ψ p.1) u) (Y p u) := by
  let h := orderedGain 1 0 false
  let v := orderedGain 0 1 true
  have hh (u : UnitInterval) : |h u|≤1 := by
    change |1*horizRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).2.2.1]
    exact (ramp_bounds u).2.2.2
  have hv (u : UnitInterval) : |v u|≤1 := by
    change |1*vertRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).1]
    exact (ramp_bounds u).2.1
  have hw (z : ℝ) (u : UnitInterval) :
      r * Real.sqrt (radicand t (signedAngle ψ z) h v u) = width r t (signedAngle ψ z) u := by
    simp [radicand,width,orderedGain,h,v,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,smul_eq_mul]
  have hs : (3:NNReal)*a<1 := by
    have hh' : (3:ℝ)*(a:ℝ)<1 := by linarith
    exact_mod_cast hh'
  obtain ⟨Y,Q,hreg,he⟩:=joint_rows n hn (Function.uncurry (posteriorForce F)) hG
    (ψ:=ψ) hr h v hh hv (orderedOp r t 0) (orderedOp r 0 1)
    (gainAffinePath r (orderedGain t 0))
    (gainAffinePath r (orderedGain 0 1)-gainAffinePath r (orderedGain 0 0)) hForce
    (fun z hz=>by rw [←orderedOp_poly];exact ColdStartV13.SignedAngularSource.actual_norm_le hr hr1 hz) hs
  refine ⟨Y,Q,hreg,fun p hp=>⟨?_,?_⟩⟩
  · rw [affine_poly,kernel,orderedOp_poly]; exact (he p hp).1
  · intro u; exact ((he p hp).2 u).trans (congrArg (fun a=>posteriorForce F a (Y p u)) (hw p.1 u))
end
end ColdStartV13.SignedAngularJointSeeds
#print axioms ColdStartV13.SignedAngularJointSeeds.actual_joint_paths

