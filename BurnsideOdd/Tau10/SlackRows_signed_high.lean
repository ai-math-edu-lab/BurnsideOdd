import BurnsideOdd.Tau10.SlackRows_ordinary_row

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR GapMid EqualityRows

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)}

private theorem predecessor {α : Type*} {a b T : List α} {l r : α} (f : FracPower a (l::T))
    (g : FracPower b (r::T)) (sz : a.length=b.length) (pos : 0<a.length) (enough : a.length≤T.length) : l=r := by
  have p := f.period 0 (by simp;omega)
  have q := g.period 0 (by simp;omega)
  obtain ⟨d,eq⟩ : ∃ d,a.length=d+1 := ⟨a.length-1,by omega⟩
  simpa [←sz,eq] using p.trans (by simpa [←sz,eq] using q.symm : (l::T)[0+a.length]?=(r::T)[0]?)

private theorem remainder_suffix {α : Type*} {D L T M B A : List α}
    (x : L++T=A++M) (y : D++T=B++M) (block : ∀ l, ¬([l] <:+ L ∧ [l] <:+ D)) : M <:+ T := by
  have sub : M <:+ L++T := x ▸ List.suffix_append _ _
  by_cases le : M.length≤T.length
  · exact List.suffix_of_suffix_length_le sub (List.suffix_append _ _) le
  obtain ⟨v,e⟩ := List.suffix_of_suffix_length_le (List.suffix_append L T) sub (by omega)
  rcases List.eq_nil_or_concat v with nil|⟨k,l,tail⟩
  · rw [nil,List.nil_append] at e;exact False.elim (le (by rw [←e]))
  · have a : L=A++v := List.append_cancel_right (bs:=T) (by simpa only [←e,List.append_assoc] using x)
    have b : D=B++v := List.append_cancel_right (bs:=T) (by simpa only [←e,List.append_assoc] using y)
    exact False.elim (block l ⟨⟨A++k,by rw [a,tail];simp [List.concat_eq_append,List.append_assoc]⟩,
      ⟨B++k,by rw [b,tail];simp [List.concat_eq_append,List.append_assoc]⟩⟩)

theorem trail_high {X F P x b mid : Wd m} (a : Face s X P b mid) (e : Extension a)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377≤n)
    (can : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (short : (e.back++mid++e.front).length<12*b.length) {T : Wd m}
    (pre : e.back++mid++e.front <+: T)
    (rayW : e.rayLeft++T=(GapMid.pw (inverseWord s b) 40++f.D₂)++f.M)
    (word : e.left++T=(f.L++f.D₃)++f.M) (hw : f.W=(e.left++T)++(f.E₃++f.R)) :
    ∃ T y Q d, e.back++mid++e.front <+: T ∧ f.M <:+ T ∧
      e.rayLeft++T=(GapMid.pw (inverseWord s b) 40++f.D₂)++f.M ∧
      (e.left++T)=(f.L++f.D₃)++f.M ∧ f.E₃++f.R=y++Q ∧
      f.W=e.left++(T++y)++Q ∧ (ctxR s.val).MaxOcc e.left (T++y) Q ∧
      d∈(ctxR s.val).Root ∧ FracPower d (T++y) ∧ d.length=b.length := by
  let ray := inverseWord s b
  let I := e.back++mid++e.front
  let pad := GapMid.pw ray 40
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have coord := congrArg List.length e.nearRay
  simp only [List.length_append,length_pw,inverseWord,winv_length] at coord
  have sub := remainder_suffix word rayW e.leftBlock
  have sz := (factor_lengths f odd floor can).2.2
  have hl := sub.length_le
  have bp := (ax.root_primitive _ f.turn.root).length_pos
  have rb : ray.length=b.length := winv_length ..
  have full : e.rayLeft++T <+: GapMid.pw ray (40+n) := by
    rw [rayW,show GapMid.pw ray (40+n)=pad++GapMid.pw ray n from
      (congrArg List.flatten (List.replicate_add 40 n ray)).trans List.flatten_append,List.append_assoc]
    exact (List.prefix_append_right_inj pad).mpr ((show f.D₂++f.M <+: f.v from f.two.hv ▸ List.prefix_append _ _).trans ⟨_,f.negative.append_winv⟩)
  have source : FracPower ray (e.rayLeft++T) := ⟨40+n,full.isInfix⟩
  have frac := S47.frac_sub source (List.suffix_append e.rayLeft T).isInfix
  have hr := ax.root_inv _ f.turn.root
  obtain ⟨Z,l,y,Q,lw,yr,mx⟩ := (ctxR s.val).exists_maxOcc ⟨ray,hr,frac⟩ e.left (f.E₃++f.R)
  obtain ⟨d,hd,fd⟩ := mx.1
  have same := ax.root_length_eq hr hd frac (S47.frac_sub fd (⟨l,y,rfl⟩ : T <:+: l++T++y))
    (by change 11*ray.length≤T.length;omega)
  have dl : d.length=ray.length := same
  have bkl := (List.prefix_append e.back (mid++e.front)).length_le
  have non : e.rayLeft≠[] := by
    intro nil;rw [nil,List.length_nil] at coord
    simp only [List.length_append] at short;omega
  have empty : l=[] := by
    rcases List.eq_nil_or_concat l with yes|⟨ls,ll,lls⟩
    · exact yes
    rcases List.eq_nil_or_concat e.rayLeft with nil|⟨rs,rr,rrs⟩
    · exact False.elim (non nil)
    have fr : FracPower ray (rr::T) := S47.frac_sub source ⟨rs,[],by rw [rrs];simp [List.concat_eq_append,List.append_assoc]⟩
    have fl : FracPower d (ll::T) := S47.frac_sub fd ⟨ls,y,by rw [lls];simp [List.concat_eq_append,List.append_assoc]⟩
    have eq := predecessor fl fr dl (by omega) (by omega)
    exact False.elim (e.leftBlock ll ⟨⟨Z++ls,by rw [lw,lls];simp [List.concat_eq_append,List.append_assoc]⟩,
      ⟨rs,by rw [eq,rrs];simp [List.concat_eq_append]⟩⟩)
  subst l
  simp only [List.append_nil,List.nil_append] at lw mx fd
  subst Z
  exact ⟨T,y,Q,d,pre,sub,rayW,word,yr,by rw [hw,yr];simp only [List.append_assoc],mx,hd,fd,dl.trans rb⟩

theorem marked_trail {X F P x b mid : Wd m} (a : Face s X P b mid) (e : Extension a)
    (f : FactorTurn s F P x b) (odd : n%2=1) (floor : 377≤n)
    (can : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can) (old : X∈(ctxR s.val).Can)
    (trim : a.trim.length<10*b.length) (short : (e.back++mid++e.front).length<12*b.length)
    {c : Wd m} (hc : c∈(ctxR s.val).Root) (don : GapMid.pw c 10 <:+: e.back++mid++e.front) :
    ∃ T, e.back++mid++e.front <+: T ∧
      e.rayLeft++T=(GapMid.pw (inverseWord s b) 40++f.D₂)++f.M ∧
      e.left++T=(f.L++f.D₃)++f.M ∧ f.W=(e.left++T)++(f.E₃++f.R) := by
  let ray := inverseWord s b
  let I := e.back++mid++e.front
  let pad := GapMid.pw ray 40
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨u,j,mark⟩ := don
  have coord := congrArg List.length e.nearRay
  simp only [List.length_append,length_pw,inverseWord,winv_length] at coord
  have orig : X=e.left++I++e.right := a.word.trans (by rw [e.nearX,e.farX];simp only [I,List.append_assoc])
  obtain ⟨_,_,_,_,_,_,_,_,T,pre,rayW,word,hw⟩ := signed_trail a f odd floor can old orig e.nearX
    (show e.back <+: I from (List.prefix_append _ _).trans (List.prefix_append _ _))
    (show e.rayLeft++I <+: _ from ⟨e.rayRight,by simp only [I,e.rayWord,List.append_assoc]⟩)
    coord.symm trim short hc mark.symm
  exact ⟨T,pre,rayW,word,hw⟩

end BurnsideOdd.TenRows.SlackRows
