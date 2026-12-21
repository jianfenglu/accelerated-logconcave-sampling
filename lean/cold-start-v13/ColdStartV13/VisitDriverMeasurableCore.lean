import ColdStartV13.VisitControllerMeasurable

/-! Borel readout of the original addressed program, including actual
rank-one conditioning, cache lookup, physical momentum refresh, and leaf
selection. The tape remains an indexed real-valued realization. -/
namespace ColdStartV13.VisitDriverMeasurable
open MeasureTheory Real WithLp
open ColdStartV13.VisitController ColdStartV13.VisitControllerMeasurable
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitFullArithmeticCore
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitArrayConditioning
open ColdStartV13.Precision
open scoped NNReal
noncomputable section

variable {p d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def Rows {B : Type*} [MeasurableSpace B] (xs : List (Ω→B)) : Prop :=
  ∀ f ∈ xs, Measurable f

theorem Rows.head {B : Type*} [MeasurableSpace B] {xs : List (Ω→B)} (h : Rows xs) (b : B) :
    Measurable fun x => (xs.map fun f => f x).headD b := by
  cases xs with
  | nil => exact measurable_const
  | cons f fs => exact h f List.mem_cons_self

theorem Rows.tail {B : Type*} [MeasurableSpace B] {xs : List (Ω→B)} (h : Rows xs) :
    Rows xs.tail := by
  cases xs with
  | nil => exact h
  | cons f fs => exact fun g hg => h g (List.mem_cons_of_mem f hg)

omit [MeasurableSpace Ω] in
theorem zip_eval {B C : Type*} (a : List (Ω→B)) (b : List (Ω→C)) (x : Ω) :
    (a.map fun f => f x).zip (b.map fun g => g x)=
      (a.zip b).map (fun t => (t.1 x,t.2 x)) := by
  induction a generalizing b with
  | nil => rfl
  | cons f a ih => cases b <;> simp [ih]

theorem cache_read_measurable (paths : List (List (Edge p))) (rows : List (Ω→Vec d))
    (hm : Rows rows) (path : List (Edge p)) :
    Measurable fun x => (cacheRead path (paths.zip (rows.map fun f => f x))).getD 0 := by
  classical
  induction paths generalizing rows with
  | nil => exact measurable_const
  | cons a paths ih =>
    cases rows with
    | nil => exact measurable_const
    | cons r rows =>
      by_cases ha : path=a
      · have he (x : Ω) : (cacheRead path ((a::paths).zip ((r::rows).map fun f => f x))).getD 0 =
            r x := by simp [cacheRead,ha]
        simpa only [he] using hm r List.mem_cons_self
      · have he (x : Ω) : (cacheRead path ((a::paths).zip ((r::rows).map fun f => f x))).getD 0 =
            (cacheRead path (paths.zip (rows.map fun f => f x))).getD 0 := by simp [cacheRead,ha]
        simpa only [he] using ih rows (fun r hr => hm r (List.mem_cons_of_mem _ hr))

theorem cache_noise_measurable (paths : List (List (Edge p))) (rows : List (Ω→Vec d))
    (hm : Rows rows) {fresh : Ω→Noise p d} (hf : ∀ a r, Measurable fun x => fresh x a r)
    (path : List (Edge p)) (role : NoiseRole) :
    Measurable fun x => cacheNoise (paths.zip (rows.map fun f => f x)) (fresh x) path role := by
  cases role with
  | physical => exact cache_read_measurable paths rows hm path
  | auxiliary => exact hf path .auxiliary
  | shift => exact hf path .shift

def directionRows (sx : Ω→ℝ) (ws : List ℝ) : List (Ω→ℝ) :=
  sx :: ((ws.map fun w x => sx x*w) ++ [fun x => √(1-(sx x)^2*(1+(ws.map fun w => w^2).sum))])

omit [MeasurableSpace Ω] in
theorem directionRows_eval (sx : Ω→ℝ) (ws : List ℝ) (x : Ω) :
    projectionDirection (sx x) ws=(directionRows sx ws).map fun f => f x := by
  simp [projectionDirection,directionRows,List.map_map,Function.comp_def]

theorem directionRows_measurable {sx : Ω→ℝ} (h : Measurable sx) (ws : List ℝ) :
    Rows (directionRows sx ws) := by
  intro r hr
  simp only [directionRows,List.mem_cons,List.mem_append,List.not_mem_nil,or_false,List.mem_map] at hr
  rcases hr with he | ⟨w,_,he⟩ | he
  · subst r; exact h
  · subst r; exact h.mul_const _
  · subst r; fun_prop

theorem weighted_accum_measurable (xs : List ((Ω→ℝ)×(Ω→Vec d)))
    (hm : ∀ a ∈ xs, Measurable a.1 ∧ Measurable a.2) :
    Measurable fun x => accumulate (xs.map fun a => (a.1 x,⟨a.2 x,none,.stop⟩)) := by
  have aux (acc : Ω→Vec d) (ha : Measurable acc) :
      Measurable fun x => (xs.map fun a => (a.1 x,(⟨a.2 x,none,.stop⟩ : Result d))).foldl
        (fun z v => z+v.1 • v.2.value) (acc x) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons b xs ih =>
      simp only [List.map_cons,List.foldl_cons]
      obtain ⟨h₁,h₂⟩ := hm b List.mem_cons_self
      exact ih (fun a ha' => hm a (List.mem_cons_of_mem b ha')) _ (ha.add (h₁.smul h₂))
  exact aux _ measurable_const

omit [MeasurableSpace Ω] in
theorem rows_mem_zip {B C : Type*} {a : List B} {b : List C} {t : B × C}
    (ht : t ∈ a.zip b) : t.1 ∈ a ∧ t.2 ∈ b := by
  induction a generalizing b with
  | nil => simp at ht
  | cons r rs ih =>
    cases b with
    | nil => simp at ht
    | cons s ss =>
      simp only [List.zip_cons_cons,List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih ht).1,List.mem_cons_of_mem _ (ih ht).2⟩

def conditionedRows (P : Ω→Vec d) (es : List (Ω→ℝ)) (zs : List (Ω→Vec d)) : List (Ω→Vec d) :=
  let corr (x : Ω) := P x - accumulate ((es.zip zs).map fun t => (t.1 x,⟨t.2 x,none,.stop⟩))
  (es.zip zs).map fun t x => t.2 x+t.1 x • corr x

omit [MeasurableSpace Ω] in
theorem conditionedRows_eval (P : Ω→Vec d) (es : List (Ω→ℝ)) (zs : List (Ω→Vec d)) (x : Ω) :
    conditionalArray (P x) (es.map fun f => f x) (zs.map fun f => f x) =
      (conditionedRows P es zs).map fun f => f x := by
  simp [conditionalArray,weightedVectors,zip_eval,conditionedRows,List.map_map,Function.comp_def]

theorem conditionedRows_measurable {P : Ω→Vec d} (hP : Measurable P) {es : List (Ω→ℝ)}
    {zs : List (Ω→Vec d)} (he : Rows es) (hz : Rows zs) : Rows (conditionedRows P es zs) := by
  have hm (t : (Ω→ℝ)×(Ω→Vec d)) (ht : t∈es.zip zs) : Measurable t.1 ∧ Measurable t.2 :=
    ⟨he _ (rows_mem_zip ht).1,hz _ (rows_mem_zip ht).2⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact (hm t ht).2.add ((hm t ht).1.smul (hP.sub (weighted_accum_measurable _ hm)))

theorem readVector_measurable (tag : VectorTag p) :
    Measurable (fun ω : Realization d => readVector ω tag) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem readScalar_measurable (j : ℕ) (i : Fin 2) :
    Measurable (fun ω : Realization d => readScalar ω j i) :=
  measurable_pi_apply _

def physicalBaseRows (p d j m : ℕ) : List (Realization d→Vec d) :=
  List.ofFn fun i : Fin m => fun ω => readVector ω (.physicalBase (p:=p) j i.val)

def decoderBaseRows (p d m : ℕ) : List (Realization d→Vec d) :=
  List.ofFn fun i : Fin m => fun ω => readVector ω (.decoderBase (p:=p) i.val)

theorem physicalBaseRows_measurable (p d j m : ℕ) : Rows (physicalBaseRows p d j m) := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact readVector_measurable _

theorem decoderBaseRows_measurable (p d m : ℕ) : Rows (decoderBaseRows p d m) := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact readVector_measurable _

theorem physicalBaseRows_eval (p d j k : ℕ) (ω : Realization d) :
    (physicalFrame (k+1) ((source ω).step p j)).base =
      (physicalBaseRows p d j ((physicalWeights p (k+1)).length+2)).map fun f => f ω := by
  simp [physicalFrame,physicalBaseRows,List.map_ofFn,Function.comp_def,source]

theorem decoderBaseRows_eval (p d k : ℕ) (ω : Realization d) :
    (decoderFrame k ((source ω).finish p)).base =
      (decoderBaseRows p d k).map fun f => f ω := by
  simp [decoderFrame,decoderBaseRows,List.map_ofFn,Function.comp_def,source]

theorem Rows.comp {B : Type*} [MeasurableSpace B] {xs : List (Ω→B)} (h : Rows xs)
    {Ω' : Type*} [MeasurableSpace Ω'] {f : Ω'→Ω} (hf : Measurable f) :
    Rows (xs.map (fun r => r ∘ f)) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact (h s hs).comp hf

theorem bareLeaf_measurable (q L : ℝ) (k : ℕ) {g : Vec d→Vec d} (hg : Measurable g) :
    Measurable (fun z : Space d×Realization d => bareLeaf (p:=p) q L k g z.1 z.2) := by
  let xs := (decoderBaseRows p d k).map fun r => r ∘ Prod.snd (α:=Space d)
  have hxs : Rows xs := (decoderBaseRows_measurable p d k).comp measurable_snd
  have hf (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun z : Space d×Realization d => ((source z.2).finish p).fresh a r) :=
    (readVector_measurable (.decoderVisit a r)).comp measurable_snd
  have hn := cache_noise_measurable (initialDecoderPaths p k) xs hxs hf
  have hX : Measurable (fun z : Space d×Realization d => z.1.ofLp) :=
    (show Measurable (WithLp.ofLp : Space d→Vec d) from WithLp.measurable_ofLp 2 (Vec d)).comp measurable_fst
  have hZ : Measurable (fun z : Space d×Realization d => ((source z.2).finish p).root) :=
    (readVector_measurable (.decoderRoot (p:=p))).comp measurable_snd
  have ht := decodeTraverse_measurable q L k hg hX hZ hn
  have hB (ω : Realization d) (z : Space d) : (decoderFrame k ((source ω).finish p)).base =
      (xs.map fun f => f (z,ω)) := by
    simpa [xs,List.map_map,Function.comp_def] using decoderBaseRows_eval p d k ω
  have he (z : Space d×Realization d) :
      bareLeaf (p:=p) q L k g z.1 z.2 = toLp 2 ((decodeTraverse q L k z.1.ofLp
        ((source z.2).finish p).root g (cacheNoise ((initialDecoderPaths p k).zip
          (xs.map fun f => f z)) ((source z.2).finish p).fresh)).output.getD 0) := by
    rw [bareLeaf,hB z.2 z.1]
    rfl
  rw [funext he]
  exact (show Measurable (toLp 2 : Vec d→Space d) from WithLp.measurable_toLp 2 (Vec d)).comp ht


theorem implementedStep_measurable (hp : 1≤p) (q L ξ : ℝ) (k : ℕ)
    {g : Vec d→Vec d} (hg : Measurable g) (j : ℕ) :
    Measurable (implementedStep (p:=p) q L ξ k g j) := by
  let B := (Space d×Space d)×Realization d
  let f (z : B) := physicalFrame (k+1) ((source z.2).step p j)
  let X (z : B) := z.1.1.ofLp
  let P (z : B) := z.1.2.ofLp
  have hX : Measurable X := (WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_fst.comp measurable_fst)
  have hP : Measurable P := (WithLp.measurable_ofLp 2 (Vec d)).comp (measurable_snd.comp measurable_fst)
  let sx (z : B) := sampleLength (1/16) (f z).g₁ (f z).g₂
  have hS : Measurable sx := by
    have h1 : Measurable (fun z : B => (f z).g₁) := (readScalar_measurable j 0).comp measurable_snd
    have h2 : Measurable (fun z : B => (f z).g₂) := (readScalar_measurable j 1).comp measurable_snd
    unfold sx sampleLength
    fun_prop
  let ws := physicalWeights p (k+1)
  let bs := (physicalBaseRows p d j (ws.length+2)).map fun r => r ∘ (Prod.snd (α:=Space d×Space d))
  have hB : Rows bs := (physicalBaseRows_measurable p d j _).comp measurable_snd
  have hBe (z : B) : (f z).base=bs.map fun r => r z := by
    simpa [f,bs,ws,List.map_map,Function.comp_def] using physicalBaseRows_eval p d j k z.2
  let es := directionRows sx (ws.map Prod.snd)
  let ys := conditionedRows P es bs
  have hys : Rows ys := conditionedRows_measurable hP (directionRows_measurable hS _) hB
  let Z (z : B) := (ys.map fun r => r z).headD 0
  have hZ : Measurable Z := hys.head _
  let cache (z : B) : Cache p d := (ws.map Prod.fst).zip (ys.tail.map fun r => r z)
  have hf (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun z : B => (f z).fresh a r) :=
    (readVector_measurable (.physicalVisit j a r)).comp measurable_snd
  have hn (a : List (Edge p)) (r : NoiseRole) :
      Measurable (fun z : B => cacheNoise (cache z) (f z).fresh a r) :=
    cache_noise_measurable _ _ hys.tail hf a r
  let F (z : B) := (physicalTraverse q L k (X z) (Z z) g (cacheNoise (cache z) (f z).fresh)).value
  have hF : Measurable F := physicalTraverse_measurable q L k hg hX hZ hn
  have h0 : Measurable (fun z : B => (f z).position) :=
    (readVector_measurable (VectorTag.position (p:=p) j)).comp measurable_snd
  have hr : Measurable (fun z : B => (f z).refresh) :=
    (readVector_measurable (VectorTag.refresh (p:=p) j)).comp measurable_snd
  have he (z : B) : implementedStep (p:=p) q L ξ k g j z =
      phaseFromCoords (outerStep (X z) (P z) (F z) (f z).position (f z).refresh ((1/2)*sx z) ξ) := by
    change phaseFromCoords ((physicalCoreRun q L ξ k (X z) (P z) g (f z).g₁ (f z).g₂
      (f z).base (f z).fresh (f z).position (f z).refresh).value.1) = _
    rw [physicalCoreRun_exact hp]
    congr 1
    change outerStep (X z) (P z)
      (physicalTraverse q L k (X z)
        (cacheFromProjected ws (conditionalArray (P z) (projectionDirection (sx z)
          (ws.map Prod.snd)) (f z).base)).1 g
        (cacheNoise (cacheFromProjected ws (conditionalArray (P z) (projectionDirection (sx z)
          (ws.map Prod.snd)) (f z).base)).2 (f z).fresh)).value
      (f z).position (f z).refresh ((1/2)*sx z) ξ = _
    rw [hBe z,directionRows_eval,conditionedRows_eval]
    have ht : (List.map (fun r => r z) ys).tail=List.map (fun r => r z) ys.tail := by
      cases ys <;> rfl
    change outerStep (X z) (P z)
      (physicalTraverse q L k (X z) (Z z) g
        (cacheNoise ((ws.map Prod.fst).zip (List.map (fun r => r z) ys).tail) (f z).fresh)).value
        (f z).position (f z).refresh ((1/2)*sx z) ξ = _
    rw [ht]
  rw [funext he]
  have hTrace : Measurable (fun z : B => outerStep (X z) (P z) (F z) (f z).position
      (f z).refresh ((1/2)*sx z) ξ) := by
    let b (z : B) := (1/2:ℝ)*sx z
    have hb : Measurable b := hS.const_mul _
    let W (z : B) := P z-b z • F z
    have hW : Measurable W := hP.sub (hb.smul hF)
    exact ((hX.add (hb.smul hW)).add (hb.smul h0)).prodMk
      (measurable_fixed_smul (hW.add (measurable_fixed_smul hr (√ξ))) (√(1+ξ))⁻¹)
  have hCoords : Measurable (phaseFromCoords (d:=d)) := by
    exact ((WithLp.measurable_toLp 2 (Vec d)).comp measurable_fst).prodMk
      ((WithLp.measurable_toLp 2 (Vec d)).comp measurable_snd)
  exact hCoords.comp hTrace

end
end ColdStartV13.VisitDriverMeasurable
