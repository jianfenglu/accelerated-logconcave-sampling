import ColdStartV13.VisitImpulseLocalClockOriginLaw
import ColdStartV13.VisitTerminalPointMark
/-! Exact tested local opening defect under the same full array law;
the score is the original native zβ and no active momentum is refreshed. -/
namespace ColdStartV13.VisitImpulseLocalClockOriginPair
open Set MeasureTheory ProbabilityTheory Real Finset InnerProductSpace InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitImpulseLocalClockOriginDefect ColdStartV13.ComparisonPhysicalDraws
open scoped ENNReal
noncomputable section

theorem young {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D Z:E) {t:ℝ} (ht:0<t):
    |inner ℝ Z D|≤t⁻¹*‖D‖^2+t*‖Z‖^2:=by
  apply (abs_real_inner_le_norm Z D).trans
  have h := sq_nonneg (‖D‖-t*‖Z‖)
  have hn : 0≤‖Z‖*‖D‖*t:=by positivity
  have hA : ‖Z‖*‖D‖*t ≤ ‖D‖^2+t^2*‖Z‖^2:=by nlinarith only [h,hn]
  calc
    _≤(‖D‖^2+t^2*‖Z‖^2)/t:=(le_div_iff₀ ht).2 hA
    _=t⁻¹*‖D‖^2+t*‖Z‖^2:=by field_simp

theorem pair_fibre (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (μ:Measure (V (Fin d))) [IsProbabilityMeasure μ] (_hKL:klDiv μ (stdGaussian (V (Fin d)))≠⊤)
    (x:V (Fin d)) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (_hs:s∈Icc (0:ℝ) (1/16)) (_hp:10≤p),
    let l:=List.ofFn a.2
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (localRetained ζ j s 1)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let g:=s*reduced C.p C.H ζ j
    let D:=fun y=>defect C hr.1 hr.2 (xₐ y) (readBlock (noise j).castSucc y)
    let Z:=fun y=>g • z μ β (normalizedRead β e y)
    let δ:=(base C)⁻¹^target
    (∫⁻ y,ENNReal.ofReal |inner ℝ (Z y) (D y)| ∂law)≤
      ENNReal.ofReal δ+ENNReal.ofReal (δ*(3*p))*klDiv μ (stdGaussian (V (Fin d))):=by
  obtain ⟨Amin,HA⟩:=VisitImpulseLocalClockOriginLaw.actual (2*target)
  refine ⟨Amin,?_⟩
  intro d C hA μ _ hKL x i a ζ s p hs hp l hr j β e law xₐ g D Z δ
  have hbase:0<base C:=lt_of_lt_of_le (by norm_num) (list_budget C i a).1
  have hδ:0<δ:=pow_pos (inv_pos.mpr hbase) _
  obtain ⟨hβ,hβp,hβ1⟩:=physical_gain hp
  have hβ2:(1/2:ℝ)≤β^2:=by
    rw [show β^2=p/(1+p) from hβp]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have he:mass e=β^2:=(local_path C.p1 ζ j hs (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num) hβ2).1
  have hgsq:g^2≤1:=by
    have hg:g=localDirection ζ j s (active j):=by
      simp [g,localDirection,retained,active_read]
    rw [hg]
    apply (Finset.single_le_sum (f:=fun k=>(localDirection ζ j s k)^2) (s:=univ)
      (fun _ _=>sq_nonneg _) (mem_univ (active j))).trans
    have hOne:s≤(1:ℝ):=hs.2.trans (by norm_num)
    exact (direction_mass C.p1 ζ j s).trans
      ((pow_le_pow_left₀ hs.1 hOne 2).trans_eq (one_pow _))
  have hz₀:Continuous (fun y:ArraySpace (Total C.p C.H+1) d=>z μ β (normalizedRead β e y)):=
    (z_C1 μ hβ1).continuous.comp (normalizedRead β e).continuous
  have hZ:Continuous Z:=hz₀.const_smul g
  have hmZ:Measurable (fun y=>ENNReal.ofReal (‖Z y‖^2)):=(hZ.norm.pow 2).measurable.ennreal_ofReal
  have hDz:(∫⁻ y,ENNReal.ofReal (‖D y‖^2) ∂law)≤ENNReal.ofReal (δ^2):=by
    simpa only [D,e,β,j,law,xₐ,l,δ,←pow_mul,Nat.mul_comm target 2] using HA C hA μ x i a ζ hs hp
  have hZz:(∫⁻ y,ENNReal.ofReal (‖Z y‖^2) ∂law)≤
      ENNReal.ofReal (3*p)*klDiv μ (stdGaussian (V (Fin d))):=by
    refine (lintegral_mono (g:=fun y=>ENNReal.ofReal (‖z μ β (normalizedRead β e y)‖^2)) ?_).trans
      (VisitTerminalPointMark.score_source μ hKL hp e he)
    intro y
    apply ENNReal.ofReal_le_ofReal
    change ‖g • z μ β (normalizedRead β e y)‖^2≤_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) hgsq
  calc
    _≤∫⁻y,ENNReal.ofReal δ⁻¹*ENNReal.ofReal (‖D y‖^2)+
        ENNReal.ofReal δ*ENNReal.ofReal (‖Z y‖^2) ∂law:=by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal |inner ℝ (Z y) (D y)|≤ENNReal.ofReal δ⁻¹*ENNReal.ofReal (‖D y‖^2)+
        ENNReal.ofReal δ*ENNReal.ofReal (‖Z y‖^2)
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),←ENNReal.ofReal_mul hδ.le,
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (young (D y) (Z y) hδ)
    _ = ENNReal.ofReal δ⁻¹*(∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂law)+
        ENNReal.ofReal δ*(∫⁻y,ENNReal.ofReal (‖Z y‖^2) ∂law):=by
      have hmU:Measurable (fun y=>ENNReal.ofReal δ*ENNReal.ofReal (‖Z y‖^2)):=measurable_const.mul hmZ
      rw [lintegral_add_right _ hmU]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal δ⁻¹*ENNReal.ofReal (δ^2)+
        ENNReal.ofReal δ*(ENNReal.ofReal (3*p)*klDiv μ (stdGaussian (V (Fin d)))):=
      add_le_add (mul_le_mul_right hDz _) (mul_le_mul_right hZz _)
    _ = _:=by
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),←mul_assoc,
        ←ENNReal.ofReal_mul hδ.le,show δ⁻¹*δ^2=δ by field_simp]
end
end ColdStartV13.VisitImpulseLocalClockOriginPair
#print axioms ColdStartV13.VisitImpulseLocalClockOriginPair.young
#print axioms ColdStartV13.VisitImpulseLocalClockOriginPair.pair_fibre

