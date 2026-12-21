import ColdStartV13.V13SignedAngularPhysicalAdjoint

/-! Dimension-independent zero-order spatial prices for the actual
augmented signed chart and canonical inverse on every prefix. -/
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCanonicalInverse
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.V13GainPhysicalSolution
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.SignedAngularInversePrice
noncomputable section
section Generic
variable {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- In the scaled-center chart, the block inverse maps a fixed test
direction to a Gaussian adjoint field of size no more than twice
the centered error coefficient times the physical rescaling. -/
theorem center_adjoint_bound (O:A×W→W) (p:A×W) (c r:ℝ)
    (hr:0<r) (hO:DifferentiableAt ℝ O p)
    (D:A×W→L[ℝ]A×W) (hDP:HasFDerivAt (fun q:A×W=>(q.1,O q)) D p)
    (hnear:‖D-ContinuousLinearMap.id ℝ (A×W)‖≤c)
    (hI:D.IsInvertible) (hInv:‖D.inverse‖≤2) (v:A) :
    let B:=fderiv ℝ (fun w=>O (p.1,w)) p.2
    let L:=fderiv ℝ (fun x=>O (r⁻¹ • x,p.2)) (r • p.1)
    B.IsInvertible ∧ ‖B.inverse‖≤2 ∧ ‖B.inverse (L v)‖≤2*c*r⁻¹*‖v‖ := by
  intro B L
  let E:=D-ContinuousLinearMap.id ℝ (A×W)
  have hD : D=(ContinuousLinearMap.fst ℝ A W).prod (fderiv ℝ O p) :=
    hDP.unique ((ContinuousLinearMap.fst ℝ A W).hasFDerivAt.prodMk hO.hasFDerivAt)
  have hB:B=(fderiv ℝ O p).comp (ContinuousLinearMap.inr ℝ A W) :=
    (hO.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have hr₀ : r⁻¹ • (r • p.1)=p.1:=by rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hL : L=(fderiv ℝ O p).comp ((ContinuousLinearMap.inl ℝ A W).comp (r⁻¹ • ContinuousLinearMap.id ℝ A)) := by
    have h := ((hasFDerivAt_id (𝕜:=ℝ) (r • p.1)).const_smul r⁻¹)
    have hc : HasFDerivAt (fun y:A=>(y,p.2)) (ContinuousLinearMap.inl ℝ A W) (r⁻¹ • (r • p.1)) :=
      hasFDerivAt_prodMk_left _ _
    have hO':DifferentiableAt ℝ O (r⁻¹ • (r • p.1),p.2):=by rw [hr₀];exact hO
    have hh:=(hO'.hasFDerivAt.comp (r • p.1) (hc.comp (r • p.1) h)).fderiv
    rw [hr₀] at hh
    exact hh
  have hz(w:W):D (0,w)=(0,B w):=by rw [hD,hB]; rfl
  have hcV : (E (r⁻¹ • v,0)).2=L v:=by rw [hL];dsimp [E];rw [hD];simp
  have hLv : ‖L v‖≤c*r⁻¹*‖v‖:=by
    rw [←hcV]
    have H:=E.le_opNorm (r⁻¹ • v,(0:W))
    have hv:‖(r⁻¹ • v,(0:W))‖=r⁻¹*‖v‖:=by
      change max ‖r⁻¹ • v‖ ‖(0:W)‖=_
      rw [norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (le_max_right _ _).trans (H.trans ((mul_le_mul_of_nonneg_right hnear
      (norm_nonneg _)).trans_eq (by rw [hv];ring)))
  have hb(w:W):‖w‖≤2*‖B w‖:=by
    have h:=D.inverse.le_opNorm (D (0,w))
    rw [hI.inverse_apply_self,hz] at h
    change max ‖(0:A)‖ ‖w‖≤‖D.inverse‖*max ‖(0:A)‖ ‖B w‖ at h
    simp only [norm_zero,max_eq_right (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  have bi:Function.Injective B:=by
    intro w z h
    have hh:=hb (w-z)
    rw [map_sub,h,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hh
    exact hh
  have bI:B.IsInvertible:=⟨(LinearEquiv.ofBijective B.toLinearMap
    ⟨bi,(LinearMap.injective_iff_surjective (f:=B.toLinearMap)).mp bi⟩).toContinuousLinearEquiv,rfl⟩
  have jj:‖B.inverse‖≤2:=B.inverse.opNorm_le_bound (by norm_num) fun w=>by
    simpa only [bI.self_apply_inverse] using hb (B.inverse w)
  refine ⟨bI,jj,?_⟩
  exact (B.inverse.le_opNorm (L v)).trans ((mul_le_mul jj hLv (norm_nonneg _) (by norm_num)).trans_eq (by ring))
end Generic

variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E × E
local notation "X" => E × (E × E)
local notation "Path" => C(UnitInterval,E)

theorem affine_via_empty (r t θ:ℝ) (p:X) (u:UnitInterval) :
    affine r t θ (packL p) u =
      r • p.1 + r • ((orderedGain t θ false u) • p.2.1 + (orderedGain t θ true u) • p.2.2) := by
  have h:=center_of_obs r t θ p.1 p.2.1 p.2.2 (affine r t θ (packL p)) (0:Path)
    (by simp; rfl) u
  simpa only [obs,map_zero,ContinuousMap.zero_apply,smul_zero,sub_zero] using h

theorem affine_max_bound {r t θ:ℝ} (hr:0≤r) (hd:t^2+θ^2<1) (p:X) :
    ‖affine r t θ (packL p)‖≤3*r*‖p‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  obtain ⟨h₁,h₂⟩:=orderedGain_sq_le t θ u
  have hg₁ : |orderedGain t θ false u|≤1 := by
    apply abs_le.mpr;constructor <;> nlinarith [sq_nonneg θ]
  have hg₂ : |orderedGain t θ true u|≤1 := by
    apply abs_le.mpr;constructor <;> nlinarith [sq_nonneg t]
  have hp₁:‖p.1‖≤‖p‖:=le_max_left _ _
  have hp₂:‖p.2.1‖≤‖p‖:=(le_max_left _ _).trans (le_max_right _ _)
  have hp₃:‖p.2.2‖≤‖p‖:=(le_max_right _ _).trans (le_max_right _ _)
  have hv(j:Bool)(z:E)(h:|orderedGain t θ j u|≤1)(hz:‖z‖≤‖p‖):
      ‖orderedGain t θ j u • z‖≤‖p‖:=by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans hz
  rw [affine_via_empty]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  have hsum:= (norm_add_le ((orderedGain t θ false u) • p.2.1) ((orderedGain t θ true u) • p.2.2)).trans
    (add_le_add (hv false _ hg₁ hp₂) (hv true _ hg₂ hp₃))
  nlinarith [mul_le_mul_of_nonneg_left hp₁ hr,mul_le_mul_of_nonneg_left hsum hr]

theorem pair_prefix_bound {t θ:ℝ} (hd:t^2+θ^2<1) (Q:Path) (u:UnitInterval) :
    ‖(prefixCLM (slope t θ false) (slope_integrable t θ false) Q u,
      prefixCLM (slope t θ true) (slope_integrable t θ true) Q u)‖≤‖Q‖ := by
  have hf(j:Bool):‖prefixCLM (slope t θ j) (slope_integrable t θ j) Q u‖≤‖Q‖:=by
    let A:Path→L[ℝ]Path:=prefixCLM (slope t θ j) (slope_integrable t θ j)
    have hA : ‖A‖≤|if j then θ else t|:=by
      simpa only [slope_abs_mass] using (prefixCLM_norm («E»:=V ι) (slope t θ j) (slope_integrable t θ j))
    have hs:|if j then θ else t|≤1:=by
      cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg t,sq_nonneg θ]
    exact ((A Q).norm_coe_le_norm u).trans ((A.le_opNorm Q).trans
      (mul_le_of_le_one_left (norm_nonneg Q) (hA.trans hs)))
  exact max_le (hf false) (hf true)

theorem full_spatial_price {F:E→ℝ} {a:NNReal} {r t θ:ℝ}
    (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1) (hsmall:(a:ℝ)*3≤1/8)
    (hF:∀b,0<b→b≤1→LipschitzWith a (posteriorForce F b))
    (Y Q:X→Path) (hQC:Differentiable ℝ Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce F (width r t θ u) (Y p u)) (u:UnitInterval) (p:X) :
    let P:=lifted r t θ Q u
    let B:=fderiv ℝ (fun q=>Q q u) p
    ‖B‖≤6*(a:ℝ)*r ∧ ‖fderiv ℝ P p-ContinuousLinearMap.id ℝ X‖≤6*(a:ℝ)*r^2 ∧
      (fderiv ℝ P p).IsInvertible ∧ ‖(fderiv ℝ P p).inverse‖≤2 := by
  intro P B
  let A : X→L[ℝ]Path := (gainAffinePath r (orderedGain t θ)).comp packL
  let M:=orderedOp (ι:=ι) r t θ
  have hdQ (p q:X) : ‖Q p-Q q‖≤(a:ℝ)*‖Y p-Y q‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    have hb:=width_bounds hr hr1 hd s
    simp only [ContinuousMap.sub_apply,hQ]
    exact ((hF _ (hb.1.trans_le hb.2.1) hb.2.2).norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left ((Y p-Y q).norm_coe_le_norm s) a.coe_nonneg)
  have hM : ‖M‖ ≤ 3 := by exact_mod_cast ColdStartV13.SignedAngularSource.actual_norm_le (ι:=ι) hr hr1 hd
  have hbound (p q:X) : ‖Q p-Q q‖≤6*(a:ℝ)*r*‖p-q‖ := by
    have he : Y p-Y q=A (p-q)+M (Q p-Q q) := by
      rw [map_sub,map_sub,hY,hY]
      change (A p+M (Q p))-(A q+M (Q q))=_
      abel
    have h₁:=norm_add_le (A (p-q)) (M (Q p-Q q))
    rw [←he] at h₁
    have h₂:‖M (Q p-Q q)‖≤3*((a:ℝ)*‖Y p-Y q‖):=
      (M.le_opNorm _).trans (mul_le_mul hM (hdQ p q) (norm_nonneg _) (by norm_num))
    have h₃:‖A (p-q)‖ ≤3*r*‖p-q‖:=affine_max_bound hr.le hd _
    have hy:‖Y p-Y q‖≤6*r*‖p-q‖:=by
      nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (Y p-Y q)),norm_nonneg (Y p-Y q)]
    exact (hdQ p q).trans ((mul_le_mul_of_nonneg_left hy a.coe_nonneg).trans_eq (by ring))
  let c:NNReal:=⟨6*(a:ℝ)*r,by positivity⟩
  have hQB:LipschitzWith c (fun q=>Q q u):=LipschitzWith.of_dist_le_mul fun q v=>by
    change ‖Q q u-Q v u‖≤6*(a:ℝ)*r*‖q-v‖
    exact ((Q q-Q v).norm_coe_le_norm u).trans (hbound q v)
  have hB:‖B‖≤6*(a:ℝ)*r:=norm_fderiv_le_of_lipschitz ℝ hQB
  let C:Path→L[ℝ]W:=((ContinuousMap.evalCLM ℝ u : Path→L[ℝ]E).comp
    (prefixCLM (slope t θ false) (slope_integrable t θ false))).prod
    ((ContinuousMap.evalCLM ℝ u : Path→L[ℝ]E).comp
    (prefixCLM (slope t θ true) (slope_integrable t θ true)))
  let V:Path→L[ℝ]X:=(ContinuousLinearMap.inr ℝ E W).comp ((-r) • C)
  have hRp(q:X):P q-q=V (Q q):=by
    change ((q.1-q.1),(q.2.1-r • (C (Q q)).1-q.2.1,q.2.2-r • (C (Q q)).2-q.2.2))=_
    ext <;> simp [V]
  have hV(q:Path):‖V q‖≤r*‖q‖:=by
    change max ‖(0:E)‖ ‖(-r) • C q‖ ≤ _
    rw [norm_zero,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hr.le]
    exact max_le (by positivity) (mul_le_mul_of_nonneg_left (pair_prefix_bound hd q u) hr.le)
  let e:NNReal:=⟨6*(a:ℝ)*r^2,by positivity⟩
  have hL:LipschitzWith e (fun q=>P q-q):=LipschitzWith.of_dist_le_mul fun q w=>by
    rw [dist_eq_norm,hRp,hRp,←map_sub,dist_eq_norm]
    exact (hV _).trans ((mul_le_mul_of_nonneg_left (hbound q w) hr.le).trans_eq (by change r*(6*(a:ℝ)*r*‖q-w‖)=6*(a:ℝ)*r^2*‖q-w‖;ring))
  have hp : DifferentiableAt ℝ P p := by
    have he : P=fun q=>q+V (Q q) := funext fun q=>by rw [←hRp]; abel
    rw [he]; exact differentiableAt_id.add (V.differentiableAt.comp p (hQC p))
  let D:=fderiv ℝ P p
  have he:‖D-ContinuousLinearMap.id ℝ X‖≤6*(a:ℝ)*r^2:=by
    have hh:=norm_fderiv_le_of_lipschitz (x₀:=p) ℝ hL
    change ‖fderiv ℝ (P-id) p‖≤(e:ℝ) at hh
    rw [(hp.hasFDerivAt.sub (hasFDerivAt_id p)).fderiv] at hh
    exact hh
  have hcap : 6*(a:ℝ)*r^2≤1/2 := by
    have hh:=mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1 (n:=2)) (show 0≤6*(a:ℝ) by positivity)
    nlinarith
  have hl (w:X): ‖w‖≤2*‖D w‖ := by
    have hd := ((D-ContinuousLinearMap.id ℝ X).le_opNorm w).trans (mul_le_mul_of_nonneg_right (he.trans hcap) (norm_nonneg w))
    change ‖D w-w‖ ≤ _ at hd
    have h:=norm_sub_le (D w) (D w-w)
    rw [sub_sub_cancel] at h
    linarith
  have hi:Function.Injective D:=by
    intro y z hz
    have h:=hl (y-z)
    rw [map_sub,hz,sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at h
    exact h
  have hI:D.IsInvertible:=⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp hi⟩).toContinuousLinearEquiv,rfl⟩
  refine ⟨hB,he,hI,D.inverse.opNorm_le_bound (by norm_num) (fun w=>?_)⟩
  simpa only [hI.self_apply_inverse] using hl (D.inverse w)
/-- The exact inverse-center adjoint column in the two original noise
blocks has uniform dimension-independent size on *every* signed prefix.
This is before any angular differentiation, and uses the physical
(unscaled) center derivative. -/
theorem full_center_adjoint_price {F:E→ℝ} {a:NNReal} {r t θ:ℝ}
    (hr:0<r) (hr1:r≤1) (hd:t^2+θ^2<1) (hsmall:(a:ℝ)*3≤1/8)
    (hF:∀b,0<b→b≤1→LipschitzWith a (posteriorForce F b))
    (Y Q:X→Path) (hQC:ContDiff ℝ 1 Q)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce F (width r t θ u) (Y p u)) (u:UnitInterval)
    (x:E) (w:W) (v:E) :
    let O:=fun q:X=>observe r t θ Q u (r⁻¹ • q.1,q.2)
    let B:=fderiv ℝ (fun s=>O (x,s)) w
    let L:=fderiv ℝ (fun y=>O (y,w)) x
    B.IsInvertible ∧ ‖B.inverse‖≤2 ∧ ‖-B.inverse (L v)‖≤12*(a:ℝ)*r*‖v‖ := by
  intro O B L
  let p:X:=(r⁻¹ • x,w)
  let P:=lifted r t θ Q u
  let C:=fderiv ℝ P p
  have hC:ContDiffAt ℝ 1 (observe r t θ Q u) p:=observe_smooth (n:=1) (hQC.contDiffAt (x:=p)) u
  have hP:ContDiffAt ℝ 1 P p:=contDiffAt_fst.prodMk hC
  obtain ⟨_,hNear,hI,hInv⟩:=full_spatial_price hr hr1 hd hsmall hF Y Q (hQC.differentiable one_ne_zero) hY hQ u p
  have h₀:=center_adjoint_bound (observe r t θ Q u) p (6*(a:ℝ)*r^2) r hr
    (hC.differentiableAt one_ne_zero) C (hP.differentiableAt one_ne_zero).hasFDerivAt hNear hI hInv v
  have hscale:r • p.1=x:=by change r • (r⁻¹ • x)=x;rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  change B.IsInvertible ∧ ‖B.inverse‖≤2 ∧ ‖B.inverse ((fderiv ℝ (fun y=>O (y,w)) (r • p.1)) v)‖≤_ at h₀
  rw [hscale] at h₀
  refine ⟨h₀.1,h₀.2.1,?_⟩
  rw [norm_neg]
  exact h₀.2.2.trans_eq (by field_simp;ring)

end
end ColdStartV13.SignedAngularInversePrice
#print axioms ColdStartV13.SignedAngularInversePrice.full_spatial_price

#print axioms ColdStartV13.SignedAngularInversePrice.full_center_adjoint_price

