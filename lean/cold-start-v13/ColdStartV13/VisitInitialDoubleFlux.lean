import ColdStartV13.VisitObservationBochnerClosure
namespace ColdStartV13.VisitInitialDoubleFlux
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.VisitInitialMovingDivergence ColdStartV13.VisitInitialObservationPotential
open ColdStartV13.VisitInitialDivergenceTower ColdStartV13.VisitInitialLieForce
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitInitialMovingDivergence.deriv_slot ColdStartV13.VisitInitialMovingDivergence.dir_mul from ColdStartV13.VisitInitialMovingDivergence
open private ColdStartV13.VisitInitialDivergenceTower.kernel_smooth ColdStartV13.VisitInitialDivergenceTower.domain_open from ColdStartV13.VisitInitialDivergenceTower
open private ColdStartV13.VisitInitialLieForce.raw_smooth from ColdStartV13.VisitInitialLieForce
open scoped Topology ContDiff NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E
local notation "O" => Set.prod (Ioi (0:ℝ)) (univ:Set E)

def secondK (f:ℝ→E→E) (X:E) (k i j:ι) (q:P) : ℝ :=
  (fderiv ℝ (fderiv ℝ (f (pars X q).1)) (pars X q).2 (basisDir i) (basisDir j)) k / 2

private theorem di_slice (G:P→ℝ) (p:P) (h:DifferentiableAt ℝ G p) (i:ι) :
    di i G p=partialD i (fun w:E=>G (p.1,w)) p.2 := by
  have hc : HasFDerivAt (fun w:E=>(p.1,w)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (congrArg (fun A:E→L[ℝ]ℝ=>A (basisDir i)) (h.hasFDerivAt.comp p.2 hc).fderiv).symm

private theorem pull_dir (f:ℝ→E→E) (X:E) (p:P) (i k:ι)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) O) (hp:p∈domain) :
    di i (fun q=>raw f X q k) p = p.1*kernel f X k i p := by
  let T := EuclideanSpace.proj (𝕜:=ℝ) k
  let s := (pars X p).1
  let y := (pars X p).2
  let c := p.1/2
  let B := c • ContinuousLinearMap.id ℝ E
  have hO : IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)) := isOpen_Ioi.prod isOpen_univ
  have hpos : pars X p∈O := ⟨Real.sqrt_pos.mpr (sub_pos.mpr hp),trivial⟩
  have hF := hf.contDiffAt (hO.mem_nhds hpos)
  have hsp : ContDiffAt ℝ ∞ (f s) y := hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hr : ContDiffOn ℝ ∞ (raw f X) domain :=
    ColdStartV13.VisitInitialLieForce.raw_smooth X hf (fun q (hq:q∈domain) => sub_pos.mpr hq)
  have hc : DifferentiableAt ℝ (fun q=>raw f X q k) p :=
    T.differentiableAt.comp p ((hr.contDiffAt (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds hp)).differentiableAt (by simp))
  rw [di_slice _ _ hc]
  have hy : HasFDerivAt (fun w:E=>X+c • w) B p.2 := B.hasFDerivAt.const_add X
  have hd := T.hasFDerivAt.comp p.2 ((hsp.differentiableAt (by simp)).hasFDerivAt.comp p.2 hy)
  change (fderiv ℝ (T ∘ f s ∘ (fun w:E=>X+c • w)) p.2) (basisDir i) = _
  rw [hd.fderiv]
  change T ((fderiv ℝ (f s) y) (c • basisDir i)) = p.1*(T (fderiv ℝ (f s) y (basisDir i))/2)
  rw [map_smul,map_smul]; change c*_ = _; dsimp only [c];ring

private theorem kernel_dir (f:ℝ→E→E) (X:E) (p:P) (i j k:ι)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) O) (hp:p∈domain) :
    di i (kernel f X k j) p = (p.1/2)*secondK f X k i j p := by
  let T := EuclideanSpace.proj (𝕜:=ℝ) k
  let s := (pars X p).1
  let y := (pars X p).2
  let c := p.1/2
  let B := c • ContinuousLinearMap.id ℝ E
  have hO : IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)) := isOpen_Ioi.prod isOpen_univ
  have hF := hf.contDiffAt (hO.mem_nhds (show pars X p∈O from ⟨Real.sqrt_pos.mpr (sub_pos.mpr hp),trivial⟩))
  have hsp : ContDiffAt ℝ ∞ (f s) y := hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hk := (ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X k j hf).contDiffAt
    (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds hp)
  rw [di_slice _ _ (hk.differentiableAt (by simp))]
  have hy : HasFDerivAt (fun w:E=>X+c • w) B p.2 := B.hasFDerivAt.const_add X
  let A := (1/2:ℝ) • (T.comp (ContinuousLinearMap.apply ℝ E (basisDir j)))
  have hG := (hsp.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hd := A.hasFDerivAt.comp p.2 (hG.hasFDerivAt.comp p.2 hy)
  have he : (fun w:E=>kernel f X k j (p.1,w))= A ∘ fderiv ℝ (f s) ∘ (fun w:E=>X+c • w) := by
    funext w; change T (fderiv ℝ (f s) (X+c • w) (basisDir j))/2=(1/2:ℝ)*(T (fderiv ℝ (f s) (X+c • w) (basisDir j))); ring
  rw [show partialD i (fun w:E=>kernel f X k j (p.1,w)) p.2 = fderiv ℝ _ p.2 (basisDir i) from rfl, he,hd.fderiv]
  change (1/2:ℝ)*T (fderiv ℝ (fderiv ℝ (f s)) y (c • basisDir i) (basisDir j)) =
    c*(T (fderiv ℝ (fderiv ℝ (f s)) y (basisDir i) (basisDir j))/2)
  rw [map_smul];change (1/2:ℝ)*(c*T (fderiv ℝ (fderiv ℝ (f s)) y (basisDir i) (basisDir j)))=_;ring

private theorem swap (f:P→ℝ) {p:P} (hf:ContDiffAt ℝ 2 f p) (i j:ι) :
    di i (di j f) p = di j (di i f) p := by
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have he (k l:ι) : di k (di l f) p = fderiv ℝ (fderiv ℝ f) p (0,basisDir k) (0,basisDir l) :=
    congrArg (fun A:P→L[ℝ]ℝ=>A (0,basisDir k))
      (((ContinuousLinearMap.apply ℝ ℝ ((0,basisDir l):P)).hasFDerivAt.comp p hd.hasFDerivAt).fderiv)
  rw [he,he];exact hf.isSymmSndFDerivAt (by simp) _ _

private theorem spatial_adj (S u:ι→P→ℝ) {p:P}
    (hS:∀ j,DifferentiableAt ℝ (S j) p)
    (hu:∀ j,ContDiffAt ℝ 2 (u j) p) (i:ι) :
    di i (adj S u) p = adj S (fun j=>di i (u j)) p + ∑ j,di i (S j) p*u j p := by
  have hd (j:ι) : DifferentiableAt ℝ (di j (u j)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,basisDir j):P)).differentiableAt.comp p
      (((hu j).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)
  have hu' (j:ι) := (hu j).differentiableAt (by norm_num)
  have ht (j:ι) : di i (fun q=>S j q*u j q-di j (u j) q) p =
      (S j p*di i (u j) p - di j (di i (u j)) p) + di i (S j) p*u j p := by
    change fderiv ℝ (fun q=>S j q*u j q-di j (u j) q) p (0,basisDir i) = _
    have dmul : DifferentiableAt ℝ (fun q=>S j q*u j q) p := (hS j).mul (hu' j)
    rw [fderiv_fun_sub dmul (hd j),sub_apply,
      ColdStartV13.VisitInitialMovingDivergence.dir_mul _ _ (hS j) (hu' j)]
    change di i (S j) p*u j p+S j p*di i (u j) p-di i (di j (u j)) p=_
    rw [swap (u j) (hu j) i j];ring
  change fderiv ℝ (fun q=>∑ j,(S j q*u j q-di j (u j) q)) p (0,basisDir i)=_
  have hd₀ (j:ι) : DifferentiableAt ℝ (fun q=>S j q*u j q-di j (u j) q) p := ((hS j).mul (hu' j)).sub (hd j)
  rw [fderiv_fun_sum (u:=univ) (fun j _=>hd₀ j),_root_.sum_apply]
  change (∑ j,di i (fun q=>S j q*u j q-di j (u j) q) p)=_
  simp_rw [ht];rw [sum_add_distrib]; rfl

private theorem scaled_adj (S u:ι→P→ℝ) (p:P) (h:∀ j,DifferentiableAt ℝ (u j) p) :
    adj S (fun j q=>(q.1/2)*u j q) p = (p.1/2)*adj S u p := by
  have hfst : HasFDerivAt (fun q:P=>q.1/2) ((1/2:ℝ) • ContinuousLinearMap.fst ℝ ℝ E) p := by
    have hh := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x:=p) |>.const_mul (1/2:ℝ)
    convert hh using 1
    funext q;change q.1/2=(1/2:ℝ)*q.1;ring
  unfold adj
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro j _
  have h₁ := ColdStartV13.VisitInitialMovingDivergence.dir_mul (fun q:P=>q.1/2) (u j) hfst.differentiableAt (h j) ((0,basisDir j):P)
  change _*(_*_) - fderiv ℝ (fun q:P=>q.1/2*u j q) p (0,basisDir j)=_
  rw [h₁,hfst.fderiv]
  change _*_ - ((1/2*(0:ℝ))*_+_*di j (u j) p)=_
  ring

set_option maxHeartbeats 1500000 in
/-- Exact second material flux at every nonzero interior time. Taking
one further material derivative has produced one nested divergence of
the literal spatial second derivative plus bounded Hessian matrix
products; the large observation/force intercept does not appear. -/
theorem actual_second_flux {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k i:ι) (p:P) (hp:p∈domain) (hne:p.1≠0) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let b := drift F X
    let S := fun j=>di j (VisitInitialObservationPotential.potential F X)
    let K := kernel f X
    let g := p.1/2
    advance b (K k) 1 i p = (1/2:ℝ)*adj S (secondK f X k i) p +
      g*(2*(∑ j,K j i p*K k j p) + ∑ j,K i j p*K k j p) := by
  intro F f b S K g
  have hO := ColdStartV13.VisitInitialDivergenceTower.domain_open (ι:=ι)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) O :=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have hraw := ColdStartV13.VisitInitialLieForce.raw_smooth X hf (fun t (ht:t∈domain)=>sub_pos.mpr ht)
  let Q := fun j:ι => fun z:P => raw f X z j
  have hQ (j:ι) : ContDiffOn ℝ ∞ (Q j) domain :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff.comp_contDiffOn hraw
  have hQd (j:ι) := ((hQ j).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hK (l j:ι) := (ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X l j hf).contDiffAt (hO.mem_nhds hp)
  have hK2 (j:ι) : DifferentiableAt ℝ (di i (K k j)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0,basisDir i):P)).differentiableAt.comp p
      (((hK k j).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero)
  have hg : DifferentiableAt ℝ (fun z:P=>z.1/2) p := by fun_prop
  have hgn : g≠0 := div_ne_zero hne (by norm_num)
  have hcn : ∀ᶠ z:P in 𝓝 p,z.1/2≠0 := hg.continuousAt.eventually_ne hgn
  have hDK (j:ι) : DifferentiableAt ℝ (secondK f X k i j) p := by
    have h : DifferentiableAt ℝ (fun z:P=>di i (K k j) z/(z.1/2)) p := by
      simpa only [div_eq_mul_inv] using (hK2 j).fun_mul (hg.fun_inv (show p.1/2≠0 from hgn))
    apply h.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hp,hcn] with z hz hn
    rw [kernel_dir f X z i j k hf hz,mul_div_cancel_left₀ _ hn]
  have hlocal (j:ι) : di i (K k j) =ᶠ[𝓝 p] fun q=>(q.1/2)*secondK f X k i j q := by
    filter_upwards [hO.mem_nhds hp] with z hz using kernel_dir f X z i j k hf hz
  have hA : adj S (fun j=>di i (K k j)) p = g*adj S (secondK f X k i) p := by
    rw [←scaled_adj S _ p hDK]
    exact Finset.sum_congr rfl (fun j _ => by
      change S j p*di i (K k j) p-fderiv ℝ (di i (K k j)) p (0,basisDir j)=_
      rw [(hlocal j).eq_of_nhds,(hlocal j).fderiv_eq];rfl)
  have derRaw (j l:ι) : di l (Q j) p = p.1*K j l p := pull_dir f X p l j hf hp
  have hb (j l:ι) : di l (fun q=>b q j) p = -g*K j l p := by
    change fderiv ℝ (fun q=> (-1/2:ℝ)*Q j q) p (0,basisDir l)=_
    rw [fderiv_const_mul (hQd j),smul_apply];change (-1/2:ℝ)*di l (Q j) p=_
    rw [derRaw];dsimp only [g];ring
  have hV (j:ι) : S j =ᶠ[𝓝 p] fun q => q.2 j + (q.1/2)*Q j q := by
    filter_upwards [hO.mem_nhds hp] with z hz using actual_score_coord hF hL hZ X z hz j
  have hσ (j:ι) : DifferentiableAt ℝ (S j) p :=
    (((EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt.comp p differentiableAt_snd).add (hg.mul (hQd j))).congr_of_eventuallyEq (hV j)
  have hσ' (j:ι) : di i (S j) p = (basisDir i) j + (g*p.1)*(K j i p) := by
    let A := (EuclideanSpace.proj (𝕜:=ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ E)
    have hd : DifferentiableAt ℝ (fun q:P=>(q.1/2)*Q j q) p := hg.mul (hQd j)
    change fderiv ℝ (S j) p (0,basisDir i)=_
    rw [(hV j).fderiv_eq]
    change fderiv ℝ (fun q=>A q + (q.1/2)*Q j q) p (0,basisDir i)=_
    rw [fderiv_fun_add A.differentiableAt hd,add_apply,A.hasFDerivAt.fderiv,
      ColdStartV13.VisitInitialMovingDivergence.dir_mul _ _ hg (hQd j)]
    rw [show fderiv ℝ (Q j) p (0,basisDir i)=p.1*K j i p from derRaw j i]
    have hf0 : fderiv ℝ (fun q:P=>q.1/2) p (0,basisDir i)=0 := by
      have hh : HasFDerivAt (fun q:P=>q.1/2) ((1/2:ℝ) • ContinuousLinearMap.fst ℝ ℝ E) p := by
        convert ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x:=p)).const_mul (1/2:ℝ) using 1
        funext q; change q.1/2=(1/2:ℝ)*q.1;ring
      rw [hh.fderiv];simp
    rw [hf0,show A (0,basisDir i)=(basisDir i) j from rfl];dsimp only [g];ring
  have hSterm : (∑ j,di i (S j) p*K k j p)=K k i p+(g*p.1)*(∑ j,K j i p*K k j p) := by
    simp_rw [hσ',add_mul,mul_assoc]
    rw [sum_add_distrib,Finset.mul_sum]
    simp [basisDir,Finset.mul_sum]
  have hE : mat b (Q k) =ᶠ[𝓝 p] adj S (K k) := by
    filter_upwards [hO.mem_nhds hp] with z hz
    let T := EuclideanSpace.proj (𝕜:=ℝ) k
    have hD := ((hraw.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
    have hcoord : mat b (Q k) z=jet f X 1 z k := by
      change fderiv ℝ (T ∘ raw f X) z (vec b z)=_
      rw [(T.hasFDerivAt.comp z hD.hasFDerivAt).fderiv];rfl
    exact hcoord.trans (actual_base_divergence hk ha hU hsc hLip x₀ hmode X k z hz)
  have hEQ : di i (mat b (Q k)) p = g*adj S (secondK f X k i) p +
      (K k i p+(g*p.1)*(∑ j,K j i p*K k j p)) := by
    change fderiv ℝ _ p (0,basisDir i)=_
    rw [hE.fderiv_eq]
    exact (spatial_adj S (K k) hσ (fun j=>(hK k j).of_le (by simp)) i).trans (by rw [hA,hSterm])
  have hmr := ColdStartV13.VisitInitialMovingDivergence.deriv_slot b (Q k)
    ((actual_drift_smooth hk ha hU hsc hLip x₀ hmode X p hp 1).differentiableAt one_ne_zero)
    (((hQ k).contDiffAt (hO.mem_nhds hp)).of_le (by simp)) i
  have hend : di i (Q k) =ᶠ[𝓝 p] fun q=>q.1*K k i q := by
    filter_upwards [hO.mem_nhds hp] with z hz using pull_dir f X z i k hf hz
  have hleft : mat b (di i (Q k)) p = K k i p+p.1*mat b (K k i) p := by
    unfold mat
    rw [hend.fderiv_eq,ColdStartV13.VisitInitialMovingDivergence.dir_mul _ _ differentiableAt_fst ((hK k i).differentiableAt (by simp)),
      fderiv_fst]
    change (1:ℝ)*_+_ = _;ring
  rw [hleft,hEQ] at hmr
  simp_rw [hb,derRaw] at hmr
  have h1 : (∑ j,(-g*K j i p)*(p.1*K k j p))= (-g*p.1)*(∑ j,K j i p*K k j p) := by
    rw [Finset.mul_sum];exact sum_congr rfl (fun j _=>by ring)
  rw [h1] at hmr
  change mat b (K k i) p - (∑ j,di j (fun q=>b q i) p*K k j p)=_
  simp_rw [hb]
  rw [show (∑ j,-g*K i j p*K k j p)=-g*(∑ j,K i j p*K k j p) from
    by rw [Finset.mul_sum];exact sum_congr rfl (fun j _=>mul_assoc ..)]
  apply mul_left_cancel₀ hne
  dsimp only [g] at *
  linear_combination hmr

end
end ColdStartV13.VisitInitialDoubleFlux
