import ColdStartV13.VisitGaussianPhysicalInverse
namespace ColdStartV13.VisitGaussianPhysicalSkew
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockProductRows ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockAxisEndpoint ColdStartV13.ClockActualAxisReadout
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.VisitGaussianInverseBound ColdStartV13.VisitGaussianPhysicalInverse
open private ColdStartV13.VisitGaussianPhysicalMultiplier.factorial_cap from ColdStartV13.VisitGaussianPhysicalMultiplier
open private ColdStartV13.VisitGaussianOperatorAlgebra.scaled from ColdStartV13.VisitGaussianOperatorAlgebra
open ColdStartV13.VisitGaussianAdmissible
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Op"=>E→L[ℝ]E
theorem geom_product (ρ:ℝ) (x:E) (A B:Mat ι) (hA:Smooth A) (hB:Smooth B) (n:ℕ) {G M L:ℝ}
    (hG:0≤G) (hM:0≤M) (hL:0≤L)
    (hAjet:∀ j≤n,Split (jetMatrix ρ x A j) (G*L^j)) (hBjet:∀ j≤n,Split (jetMatrix ρ x B j) (M*L^j)):
    Split (jetMatrix ρ x (matProduct A B) n) (G*M*(2*L)^n):=by
  have h (p:Allocation ι n) (hp:p∈allocations n):Split (matTerm ρ x A B p) (G*M*L^n):=by
    have hP:=p.length_eq
    have he:(G*L^p.left)*(M*L^p.right)=G*M*L^n:=by
      rw [show L^n=L^p.left*L^p.right by rw [←pow_add,hP]];ring
    rw [←he]
    exact term_bound ρ x A B p hp (by positivity) (by positivity) (hAjet _ (by omega)) (hBjet _ (by omega))
  have count (n:ℕ):((allocations (ι:=ι) n).length)=2^n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>simp only [allocations,List.length_append,List.length_map,ih,pow_succ];omega
  have hh:=split_list (allocations n) (matTerm ρ x A B) (fun _=>G*M*L^n) h
  rw [jetMatrix_mul ρ x A B hA hB n]
  simpa only [List.map_const',List.sum_replicate,nsmul_eq_mul,count,Nat.cast_pow,Nat.cast_ofNat,mul_pow,
    show ∀ a b c:ℝ,a*(b*c)=b*(a*c) from fun _ _ _=>by ring] using hh

private theorem negJet (ρ:ℝ) (A:Mat ι) (_hA:Smooth A) (n:ℕ) (x:E):
    jetMatrix ρ x (fun i j z=>-A i j z) n=fun w i j=>-jetMatrix ρ x A n w i j:=by
  funext w i j
  unfold jetMatrix jet
  induction List.ofFn w generalizing x with
  | nil=>rfl
  | cons k I ih=>
    change ρ*partialD k (scaledDerivatives ρ I (fun z=>-A i j z)) x=_
    have eq (y:E):scaledDerivatives ρ I (fun z=>-A i j z) y= -scaledDerivatives ρ I (A i j) y:=ih y
    rw [funext eq]
    simp [partialD,scaledDerivatives,fderiv_fun_neg]

/-- The regularity cost of the literal clock matrix -J DₓS, simultaneously over
every spatial derivative, all splits, and every Gaussian source evaluation point. -/
theorem actual_skew_coefficient {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ):
    let ρ:=Real.sqrt (1-s^2)/2
    let T:=fun p:E×E=>S p s
    let J:=fun w=>fderiv ℝ φ.symm (φ w)
    let K:=fun w=>-((J w).comp (centerJac T x w))
    let g:=Real.exp (a*r^2*s)
    let base:=16*((N:ℝ)+1)^2*(1+g*(16*a*r^2*s))
    Smooth (entries K) ∧ ∀ w n,n≤N→Split (jetMatrix ρ w (entries K) n)
      (g*(16*a*r*s)*(2*base)^n):=by
  intro ρ T J K g base
  let G:=fun x w=>S (x,w) s-w
  let X:=jacMat G none x
  let A:=entries J
  have ht:ContDiff ℝ ω T:=actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS
  have Hi:=actual_inverse_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N
  have HA:Smooth A:=Hi.1
  have HC:∀ i j,Good (X i j):=fun i j=>ColdStartV13.VisitGaussianPhysicalOutput.physical_axis_good hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x none j i
  have HX:Smooth X:=fun i j=>(HC i j).smooth
  have eX (i j:ι) (w:E):X i j w=entry (centerJac T x w) i j:=by
    change ColdStartV13.GainAxisNativeJacobian.nativeJac G none x w (basisDir j) i=_
    rw [(axis_residual_native_read T (ht.of_le (by simp)) x w).1];rfl
  have eK:entries K=fun i j w=>-matProduct A X i j w:=by
    funext i j w
    change -entry ((J w).comp (centerJac T x w)) i j = -(∑ k,entry (J w) i k*X k j w)
    rw [entry_comp];simp only [eX]
  have hP:Smooth (matProduct A X):=by
    intro i j;exact ContDiff.sum (fun k _=>(HA i k).mul (HX k j))
  have hC:0≤16*a*r*s:=by positivity
  have hg:0≤g:=(Real.exp_pos _).le
  have hB:0≤base:=by dsimp [base];positivity
  have hbase:8*((N:ℝ)+1)≤base:=by
    let t:ℝ:=(N:ℝ)+1
    have ht':1≤t:=by dsimp [t];exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hp:0≤g*(16*a*r^2*s):=by positivity
    change 8*t≤16*t^2*(1+_)
    nlinarith only [mul_nonneg (sq_nonneg t) hp,mul_nonneg (sub_nonneg.mpr ht') (show 0≤t by linarith),ht']
  refine ⟨fun i j=>eK ▸ (hP i j).neg,fun w n hn=>?_⟩
  have hsrc (j:ℕ) (hj:j≤n):Split (jetMatrix ρ w X j) ((16*a*r*s)*base^j):=by
    have h:=actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w none j
    have hz:units none r*(16*a*r^2*s)=16*a*r*s:=by simp [units];field_simp
    have hh:Split (jetMatrix ρ w X j) ((16*a*r*s)*((j+1).factorial:ℝ)*8^j):=by
      simpa only [Split,ρ,X,G,hz] using h.1
    have hf:((j+1).factorial:ℝ)≤((N:ℝ)+1)^j:=by exact_mod_cast ColdStartV13.VisitGaussianPhysicalMultiplier.factorial_cap N j (hj.trans hn)
    have cb:((j+1).factorial:ℝ)*8^j≤base^j:=by
      calc _ ≤ ((N:ℝ)+1)^j*8^j:=mul_le_mul_of_nonneg_right hf (by positivity)
           _ = (8*((N:ℝ)+1))^j:=by rw [mul_pow,mul_comm]
           _ ≤ _:=pow_le_pow_left₀ (by positivity) hbase j
    have hp:((16*a*r*s)*((j+1).factorial:ℝ)*8^j)≤(16*a*r*s)*base^j:=by rw [mul_assoc];gcongr
    intro p hp' hneg u v;exact (hh p hp' hneg u v).trans (by gcongr)
  have hprod:=geom_product ρ w A X HA HX n hg hC hB (fun j hj=>Hi.2 w j (hj.trans hn)) hsrc
  rw [eK,negJet ρ (matProduct A X) hP];exact split_negative hprod
end
end ColdStartV13.VisitGaussianPhysicalSkew
#print axioms ColdStartV13.VisitGaussianPhysicalSkew.actual_skew_coefficient
