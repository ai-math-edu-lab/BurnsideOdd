import BurnsideOdd.Tau10.RankPlacement_tiles
import BurnsideOdd.Sp12ZLemma3

namespace BurnsideOdd.RankPlacement

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X Sp12Y Sp12Z

section

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem guard_entry_bound10 {W u v f : Wd m} {p b K t : ℕ} (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 53 W p u) (occ : OccAt (ctxR T) 53 W b v)
    (hb : p<b) (hf : f ∈ (ctxR T).Root) (frac : FracPower f v)
    (short : S47.Short (ctxR T) t (win W (p+u.length) (K-(p+u.length))))
    (hend : b+v.length ≤ K) (hK : K ≤ W.length) : v.length < (11+t)*f.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  have overlap := guard.overlap ax occ hb hg fg hf frac
  rw [ctxR_τ] at overlap
  have minle := Nat.mul_le_mul_left 11 (Nat.min_le_right g.length f.length)
  have after := guard.lt_end ax (by change 11≤53;decide) occ hb
  let j := max b (p+u.length)
  let e := b+v.length
  have sub := win_sub W (i:=p+u.length) (l:=K-(p+u.length)) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) (by omega)
  have sv := win_sub W (i:=b) (l:=v.length) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) occ.end_le
  rw [occ.win] at sv
  have lt := short f hf _ sub (S47.frac_sub frac sv)
  rw [win_length (by dsimp [j,e];omega)] at lt
  rw [Nat.add_mul]
  dsimp [j,e] at lt
  omega

end

theorem run_one_short10 {m n : ℕ} (T : TowerFull m n 10 0 (1 : ℕ∞)) (hn : 377 ≤ n)
    {D : Wd m} (run : P719a.Lr D) : S47.Short (ctxR T) 1 D := by
  intro c hc w sub fc
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨r,h⟩ := fc.letters
  by_contra! bound
  have pos := (ax.root_primitive c hc).length_pos
  have hit : c.rotate r <:+: w := by
    apply infix_of_getElem (o:=0) (by simp;omega)
    intro i hi
    rw [Nat.zero_add, h i (by rw [List.length_rotate] at hi;omega),
      ← pw_of_lt hi,pw_rotate pos]
  have hr := ax.root_rotate c hc r
  have len := Low.root_len_two T (by omega) hr
  have prim := ax.root_primitive _ hr
  rcases P719a.lr_eq_rep (P719a.lr_infix run (hit.trans sub)) with e | ⟨d,e⟩
  · rw [e] at len;simp at len
  · have := prim [d] (c.rotate r).length (by rwa [List.flatten_replicate_singleton])
    omega

theorem rankTwo_small_entrant10 {m n : ℕ} (T : TowerFull m n 10 0 (1 : ℕ∞)) (hn : 377 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    {W P u D F R c v : Wd m} {b : ℕ} (spell : W=P++u++D++F++R)
    (guard : OccAt (ctxR T) 53 W P.length u) (high : OccAt (ctxR T) 53 W b v)
    (run : P719a.Lr D) (stream : FracPower V F) (afterGuard : P.length < b)
    (ends : b+v.length≤(P++u++D++F).length) (hc : c ∈ (ctxR T).Root) (fc : FracPower c v) :
    v.length < 65*c.length := by
  have sh := (run_one_short10 T hn run).append (WindowStream.stream_short T hn h F stream)
  have weq : W=(P++u)++(D++F)++R := by simp only [spell,List.append_assoc]
  have winEq := win_of_eq weq
  rw [List.length_append] at winEq
  have len : (P++u++D++F).length-(P.length+u.length)=(D++F).length := by
    simp only [List.length_append];omega
  apply guard_entry_bound10 T (hyps T (by omega) (by decide) (by omega)).1 guard high afterGuard hc fc
    (K:=(P++u++D++F).length) (t:=54) _ ends (by rw [spell];simp)
  rwa [len,winEq]

section

variable {m : ℕ}

def LeftChain10 (C : RankCtx (Fin m × Bool)) (X P u : Wd m) (h : ℕ) : Prop :=
  ∃ (sites : List (ℕ × ℕ)) (r : ℕ), r ≤ h ∧ PeriodSlot C (seg X r h) ∧
    (∀ s ∈ sites, OccAt C 53 X s.1 (seg X s.1 s.2) ∧ P.length < s.1 ∧ s.2 < h ∧
      ∃ c ∈ C.Root, FracPower c (seg X s.1 s.2) ∧ 65*c.length ≤ s.2-s.1) ∧
    ∀ i j, P.length+u.length ≤ i → i ≤ j → j ≤ h →
      (∀ x, i ≤ x → x < j → x < r ∧ ∀ s ∈ sites, ¬(s.1 ≤ x ∧ x < s.2)) → P719a.Lr (seg X i j)

def RightChain10 (C : RankCtx (Fin m × Bool)) (X P u : Wd m) (h : ℕ) : Prop :=
  ∃ (sites : List (ℕ × ℕ)) (r : ℕ), h ≤ r ∧ PeriodSlot C (seg X h r) ∧
    (∀ s ∈ sites, OccAt C 53 X s.1 (seg X s.1 s.2) ∧ h < s.1 ∧ s.2 < P.length+u.length ∧
      ∃ c ∈ C.Root, FracPower c (seg X s.1 s.2) ∧ 65*c.length ≤ s.2-s.1) ∧
    ∀ i j, h ≤ i → i ≤ j → j ≤ P.length →
      (∀ x, i ≤ x → x < j → r ≤ x ∧ ∀ s ∈ sites, ¬(s.1 ≤ x ∧ x < s.2)) → P719a.Lr (seg X i j)

variable {n : ℕ} (T : TowerFull m n 10 0 (1 : ℕ∞))

private theorem root_pos' (hn : 377 ≤ n) {c : Wd m} (hc : c ∈ (ctxR T).Root) : 0 < c.length :=
  ((hyps T (by omega) (by decide) (by omega)).1.root_primitive c hc).length_pos

theorem left_terminal10 (hn : 377 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    {X P u S I : Wd m} {pp α β hL : ℕ}
    (turn : Turned T (tieCR T) X P u S) (run : P719a.Lr I) (cut : S = I ++ X.drop pp)
    (chain : LeftChain10 (ctxR T) X P u hL) (hα : pp ≤ α) (ab : α ≤ β) (bh : β ≤ hL)
    (hx : hL ≤ X.length) (stream : FracPower V (seg X α β)) :
    TerminalSites (ctxR T) (seg X α β) (pp < α) True := by
  obtain ⟨sites,r,rh,rp,strict,gaps⟩ := chain
  have spell : X = P ++ u ++ (I ++ X.drop pp) := by rw [← cut]; exact turn.1.1
  have lp : pp = P.length+u.length+I.length := by
    have e := congrArg List.length spell
    simp only [List.length_append, List.length_drop] at e
    omega
  have pos {s : ℕ × ℕ} (mem : s ∈ sites) : s.1 < s.2 := by
    obtain ⟨_,_,_,c,hc,_,big⟩ := strict s mem
    have := root_pos' T hn hc
    omega
  apply sites_restrict (sites ++ [(r,hL)]) (g0 := P.length+u.length) (h := hL) (by omega) ab bh hx
  · intro s mem
    rcases List.mem_append.mp mem with m1 | m2
    · exact (pos m1).le
    · rw [List.mem_singleton.mp m2]; exact rh
  · intro s mem
    rcases List.mem_append.mp mem with m1 | m2
    · obtain ⟨_,_,_,c,hc,f,_⟩ := strict s m1
      exact ⟨c,hc,f⟩
    · rw [List.mem_singleton.mp m2]; exact rp
  · intro s mem h1 h2
    rcases List.mem_append.mp mem with m1 | m2
    · obtain ⟨occ,after,_,c,hc,f,big⟩ := strict s m1
      have lt := pos m1
      by_cases far : β ≤ s.2
      · exact Or.inr (Or.inl ⟨trivial,far⟩)
      by_cases near : α ≤ s.1
      · exact Or.inr (Or.inr ⟨near,by omega,c,hc,f,by omega⟩)
      by_cases clip : pp < α
      · exact Or.inl ⟨clip,by omega⟩
      exfalso
      have eq : α = pp := by omega
      rw [eq] at stream
      have w : X = P ++ u ++ I ++ seg X pp β ++ X.drop β := by
        conv_lhs => rw [spell, ← S71d.seg_drop X (show pp ≤ β by omega)]
        simp only [List.append_assoc]
      have small := rankTwo_small_entrant10 T hn h w ⟨P,S,turn.1,rfl⟩ occ run stream after
        (by
          rw [S71d.length_seg _ (by omega)]
          simp only [List.length_append]
          rw [S71d.length_seg _ (by omega)]
          omega) hc f
      rw [S71d.length_seg _ (by omega)] at small
      omega
    · rw [List.mem_singleton.mp m2] at h1 h2 ⊢
      exact Or.inr (Or.inl ⟨trivial,bh⟩)
  · intro i j gi ij jh miss
    apply gaps i j gi ij jh
    intro x ix xj
    have no := fun s mem => miss x ix xj s (List.mem_append_left _ mem)
    have nr := miss x ix xj (r,hL) (List.mem_append_right _ (List.mem_singleton_self _))
    exact ⟨by simp only at nr; omega,no⟩

theorem right_terminal10 (hn : 377 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec 1) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    {X P u S : Wd m} {qq α β H : ℕ}
    (turn : Turned T (tieCR T) X P u S) (hq : qq ≤ P.length)
    (run : P719a.Lr (seg X qq P.length))
    (chain : RightChain10 (ctxR T) X P u H) (hα : H ≤ α) (ab : α ≤ β) (bq : β ≤ qq)
    (stream : FracPower V (seg X α β)) :
    TerminalSites (ctxR T) (seg X α β) True (β < qq) := by
  obtain ⟨sites,r,hr,rp,strict,gaps⟩ := chain
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have px : P.length+u.length ≤ X.length := by
    have e := congrArg List.length turn.1.1
    simp only [List.length_append] at e
    omega
  have guard : OccAt (ctxR T) 53 X P.length u := ⟨P,S,turn.1,rfl⟩
  have pos {s : ℕ × ℕ} (mem : s ∈ sites) : s.1 < s.2 := by
    obtain ⟨_,_,_,c,hc,_,big⟩ := strict s mem
    have := root_pos' T hn hc
    omega
  apply sites_restrict ((H,r) :: sites) (g0 := H) (h := P.length) hα ab (by omega) (by omega)
  · intro s mem
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1]; exact hr
    · exact (pos m2).le
  · intro s mem
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1]; exact rp
    · obtain ⟨_,_,_,c,hc,f,_⟩ := strict s m2
      exact ⟨c,hc,f⟩
  · intro s mem h1 h2
    rcases List.mem_cons.mp mem with m1 | m2
    · rw [m1] at h1 h2 ⊢
      exact Or.inl ⟨trivial,hα⟩
    obtain ⟨occ,after,before,c,hc,f,big⟩ := strict s m2
    have lt := pos m2
    by_cases near : s.1 ≤ α
    · exact Or.inl ⟨trivial,near⟩
    by_cases inside : s.2 ≤ β
    · exact Or.inr (Or.inr ⟨by omega,inside,c,hc,f,by omega⟩)
    by_cases clip : β < qq
    · exact Or.inr (Or.inl ⟨clip,by omega⟩)
    exfalso
    have eq : β = qq := by omega
    have vl : (seg X s.1 s.2).length = s.2-s.1 := S71d.length_seg _ (by omega)
    have sp : s.1 < P.length := by
      by_contra! ge
      rcases Nat.eq_or_lt_of_le ge with e | lt'
      · rw [← e] at occ
        have := congrArg List.length (guard.unique occ)
        omega
      · have := guard.lt_end ax (by change 11≤53;decide) occ lt'
        omega
    obtain ⟨g,hg,fg,_⟩ := guard.root
    have ov := occ.overlap ax guard sp hc f hg fg
    change s.1 + _ < P.length + (10+1) * min c.length g.length at ov
    have mn := Nat.min_le_left c.length g.length
    let e' := min s.2 P.length
    have sh : S47.Short (ctxR T) 54 (seg X α qq ++ seg X qq P.length) :=
      (WindowStream.stream_short T hn h _ (by rw [← eq]; exact stream)).append (run_one_short10 T hn run)
    rw [GapMid.seg_append X (by omega) hq (by omega)] at sh
    have part := sh c hc (seg X s.1 e') (S71d.seg_sub _ (by omega) (by omega))
      (S47.frac_sub f (S71d.seg_sub _ le_rfl (by omega)))
    rw [S71d.length_seg _ (by omega)] at part
    rw [vl] at ov
    have := Nat.mul_le_mul_left 11 mn
    omega
  · intro i j gi ij jh miss
    apply gaps i j gi ij jh
    intro x ix xj
    have no := fun s mem => miss x ix xj s (List.mem_cons_of_mem _ mem)
    have nr := miss x ix xj (H,r) (List.mem_cons_self ..)
    exact ⟨by simp only at nr; omega,no⟩

end

variable {m n : ℕ}

def LeftGuardChain10 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 10 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 10 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (11 ≤ mm ∨ Tight s.val V) →
    ∀ (g : RankPlacement10 s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)) (P u S I : Wd m),
      Turned s.val (tieCR s.val) g.X P u S → P719a.Lr I → S = I ++ g.X.drop g.pp →
      g.pp < g.qq → g.pp < g.L.length → LeftChain10 (ctxR s.val) g.X P u g.L.length

def RightGuardChain10 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 10 1) {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm},
    Pre s.val (tieCR s.val) (s.val.dec 1) A B A' E B' V a₀ a₁ G kr mm 10 pre suf →
    ProdInst s.val (s.val.dec 1) A' E B' → (11 ≤ mm ∨ Tight s.val V) →
    ∀ (g : RankPlacement10 s.val A' E B' V (q0 s.val (s.val.dec 1) A' E B' pre)) (P u S : Wd m),
      Turned s.val (tieCR s.val) g.X P u S → g.pp < P.length → g.qq ≤ P.length →
      P719a.Lr (seg g.X g.qq P.length) → g.pp < g.qq →
      g.L.length+(g.d++g.f++g.e).length < g.qq →
      RightChain10 (ctxR s.val) g.X P u (g.L.length+(g.d++g.f++g.e).length)

def PrefixChain10 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 10 1) {X A L P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) → A ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    L <+: X → L <+: A → Turned s.val (tieCR s.val) X P u S → P.length+u.length < L.length →
    LeftChain10 (ctxR s.val) X P u L.length

def SuffixChain10 (m n : ℕ) : Prop :=
  ∀ (s : Final5.Stage3 m n 10 1) {X B R P u S : Wd m},
    X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) → B ∈ (rankData s.val (tieCR s.val) (s.val.dec 1)).Can →
    R <:+ X → R <:+ B → Turned s.val (tieCR s.val) X P u S → X.length-R.length < P.length →
    RightChain10 (ctxR s.val) X P u (X.length-R.length)

variable {m n : ℕ}

private theorem witnesses (s : Final5.Stage3 m n 10 1) (hn : 377≤n) {A' E B' : Wd m}
    (prod : ProdInst s.val (s.val.dec 1) A' E B') :
    ∃ A B, A∈(rankData s.val (tieCR s.val) (s.val.dec 1)).Can ∧
      B∈(rankData s.val (tieCR s.val) (s.val.dec 1)).Can ∧ A' <+: A ∧ B' <:+ B := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 s.val (s.val.dec 1) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := s.val.ih10 1 le_rfl A B (comp hA) (comp hB)
  exact ⟨A,B,hA,hB,⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩,⟨_,eb.symm⟩⟩

theorem leftGuardChain_of_prefix10 (hn : 377≤n) (pc : PrefixChain10 m n) : LeftGuardChain10 m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark g P u S I turn run cut raw lx
  obtain ⟨Aw,_,ca,_,pa,_⟩ := witnesses s hn prod
  have spell : g.X = P ++ u ++ (I ++ g.X.drop g.pp) := by rw [← cut]; exact turn.1.1
  have lp : g.pp ≤ g.X.length := by
    have := g.cut.2.2.2.2.2.1; have := g.cut.2.2.2.2.1; omega
  have len := congrArg List.length spell
  simp only [List.length_append, List.length_drop] at len
  exact pc s g.scan ca ⟨(g.d++g.f++g.e)++g.R,by rw [g.old];simp only [List.append_assoc]⟩
    (g.inLeft.trans pa) turn (by omega)

theorem rightGuardChain_of_suffix10 (hn : 377≤n) (sc : SuffixChain10 m n) : RightGuardChain10 m n := by
  intro s A B A' E B' V a₀ a₁ G pre suf kr mm h prod mark g P u S turn pP qP run pq hq
  obtain ⟨_,Bw,_,cb,_,pb⟩ := witnesses s hn prod
  have ex : g.X.length-g.R.length = g.L.length+(g.d++g.f++g.e).length := by
    rw [g.old];simp only [List.length_append];omega
  have r := sc s g.scan cb ⟨g.L++(g.d++g.f++g.e),g.old.symm⟩ (g.inRight.trans pb) turn (by omega)
  rwa [ex] at r

end BurnsideOdd.RankPlacement
