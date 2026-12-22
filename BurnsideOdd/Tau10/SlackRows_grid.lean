import BurnsideOdd.Tau10.SlackRows_housed

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private housed_read from BurnsideOdd.Tau10.SlackRows_housed in
private theorem read_sides (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) :
    (∀ j ∈ (r.a.slot 1).marks w, w.mark <:+: r.a.p.side₁) ∧
    (∀ j ∈ (r.a.slot 3).marks w, w.mark <:+: r.a.p.side₂) := by
  let p := r.a.p
  constructor
  · intro j hj
    have eq : r.a.cuts.X = p.near++p.side₁++(p.ordinary++p.side₂++p.forward++p.far) := by
      simpa [p,Spelling.words,List.append_assoc] using r.a.spell
    rw [←GapMid.seg_eq eq]
    apply housed_read r key (i:=1) (j:=j) le_rfl (Nat.le_add_right _ _) _ _ _ hj
    all_goals simp [Layout.bd,Spelling.words,List.take,p,interior,Nat.add_assoc]
  · intro j hj
    let L := p.near++p.side₁++p.ordinary
    have eq : r.a.cuts.X = L++p.side₂++(p.forward++p.far) := by
      simpa [L,p,Spelling.words,List.append_assoc] using r.a.spell
    rw [←GapMid.seg_eq eq]
    apply housed_read r key (i:=3) (j:=j) _ (Nat.le_add_right _ _) _ _ _ hj
    all_goals simp [Layout.bd,Spelling.words,List.take,L,p,interior,Nat.add_assoc]

theorem no_side_marks (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377≤n) :
    (r.a.slot 1).marks w=∅ ∧ (r.a.slot 3).marks w=∅ := by
  have rd := read_sides r key
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have no {a b t : Wd m} (tri : C.Tri a b t) : ¬ w.mark <:+: t := by
    intro hit
    have pw : GapMid.pw (w.a₀++w.a₁) 10 <:+: w.mark := by
      change _ <:+: GapMid.pw (w.a₀++w.a₁) w.mm ++ w.a₀
      rw [r.ten]; exact (List.prefix_append _ _).isInfix
    exact ax.side_runs t ⟨_,_,_,tri,Or.inr (Or.inr rfl)⟩ _ w.pre.2.2.1.1 (pw.trans hit)
  obtain ⟨h,ordinary|forward⟩ := spellings r key
  · obtain ⟨d₁,d₂,d₃,M,e₁,e₂,e₃,v,Y,p,two,_,_,sp⟩ := ordinary
    have inf (a b c : Wd m) : P719.dM c a b <:+: c := ⟨_,_,(P719.decomp c a b).symm⟩
    constructor
    · apply Finset.eq_empty_of_forall_notMem; intro j hj
      have hit := rd.1 _ hj
      rw [sp] at hit
      exact no two.triD (hit.trans (inf _ _ _))
    · apply Finset.eq_empty_of_forall_notMem; intro j hj
      have hit := rd.2 _ hj
      rw [sp] at hit
      exact no two.triE (hit.trans (inf _ _ _))
  · obtain ⟨pre,d,e,ρ,d₂,d₃,v,Y,e₁,e₂,K,tail,sp,_,_,_,_,_,_,p,tri,_,D,_⟩ := forward
    constructor
    · apply Finset.eq_empty_of_forall_notMem; intro j hj
      have hit := rd.1 _ hj
      rw [sp] at hit
      have dt : d <+: d₃ := ⟨e₁++K,by simpa only [List.append_assoc] using D.symm⟩
      have tr : C.Tri pre d₂ d₃ := by change (ctxR s.val).Tri _ _ _; rw [ctxR_Tri]; exact p.tri
      exact no tr (hit.trans dt.isInfix)
    · apply Finset.eq_empty_of_forall_notMem; intro j hj
      have hit := rd.2 _ hj
      rw [sp] at hit
      exact no tri hit

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
private theorem adjacent {a : Layout w} {j l u : ℕ} (ig : u∈grid w)
    (lo : a.firstSplit l=some (visible w (a.bd j)))
    (hi : a.firstSplit u=some (visible w (a.bd (j+1))))
    (lt : visible w (a.bd j) < visible w (a.bd (j+1)))
    (empty : (a.slot j).marks w=∅) : l+1=u := by
  have ord := (split_order lo hi lt).1
  by_contra ne
  have bt : l+1 < u := by omega
  have a₁ := grid_gap (w:=w) (Nat.lt_succ_self l)
  change start w l+w.mark.length ≤ start w (l+1) at a₁
  have a₂ := grid_gap (w:=w) bt
  have cuts (i c : ℕ) (fc : a.firstSplit i=some c) : start w i<c ∧ c<start w i+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _ = some c from fc)
  have cl := cuts _ _ lo
  have cr := cuts _ _ hi
  obtain ⟨range,finish⟩ := Finset.mem_filter.mp ig
  have rg := Finset.mem_range.mp range
  have mem : l+1∈(a.slot j).marks w := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,
      (by change visible w (a.bd j) ≤ _; omega), (by change _ ≤ visible w (a.bd (j+1)); omega)⟩
  simp [empty] at mem

open private monotone_bd monotone_visible from BurnsideOdd.Tau10.SlackRows_placement in
theorem four_consecutive (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377≤n)
    (vac : r.a.middleHousing=0) :
    ∃ i, [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      i+3∈grid w ∧ r.a.cuts.raw≤start w i ∧ start w (i+3)+w.mark.length≤r.a.cuts.rawEnd := by
  let b := fun i => visible w (r.a.bd i)
  have mono : Monotone b := monotone_visible.comp (monotone_bd r.a)
  have ns := no_side_marks r key floor
  have em : (r.a.slot 2).marks w ∪ (r.a.slot 4).marks w=∅ := Finset.card_eq_zero.mp vac
  have none := Finset.union_eq_empty.mp em
  obtain ⟨nd,_⟩ := vacant_cuts r key vac
  have nod : (innerCuts r.a).Nodup := by
    exact ((List.nodup_append.mp (List.nodup_append.mp nd).1).2.1)
  have chain (e f g : ℕ) (cuts : innerCuts r.a=[b 1,b 2,b (f+1),b 5])
      (eqe : b e=b 2) (eqf : b f=b e) (eqg : b g=b (f+1)) (endg : b (g+1)=b 5)
      (ord₁ : 2≤f+1) (ord₂ : f+1≤5)
      (efree : (r.a.slot f).marks w=∅) (gfree : (r.a.slot g).marks w=∅) :
      ∃ i, [i,i+1,i+2,i+3].map r.a.firstSplit=(innerCuts r.a).map some ∧
      i+3∈grid w ∧ r.a.cuts.raw≤start w i ∧ start w (i+3)+w.mark.length≤r.a.cuts.rawEnd := by
    rw [cuts] at nod ⊢
    simp at nod
    have inc₁ := mono (show 1≤2 by decide)
    have inc₂ := mono ord₁
    have inc₃ := mono ord₂
    have all := vacant_raw_marks r key vac
    rw [cuts] at all
    obtain ⟨i,_,fi,left,_⟩ := all (b 1) (by simp)
    obtain ⟨j,jg,fj,_,_⟩ := all (b 2) (by simp)
    obtain ⟨l,lg,fl,_,_⟩ := all (b (f+1)) (by simp)
    obtain ⟨t,tg,ft,_,right⟩ := all (b 5) (by simp)
    have x := adjacent (j:=1) jg fi fj (by change b 1 < b 2; omega) ns.1
    have y := adjacent (j:=f) lg (by simpa only [←eqe,←eqf] using fj) fl
      (by change b f < b (f+1); omega) efree
    have z := adjacent (j:=g) tg (by change _=some (b g); rwa [eqg])
      (by change _=some (b (g+1)); rwa [endg]) (by change b g < b (g+1); omega) gfree
    subst j; subst l; subst t
    refine ⟨i,?_,tg,left,right⟩
    simp only [List.map_cons,List.map_nil,fi,fj,fl,ft]
  by_cases ord : r.a.p.ordinary=[]
  · have eq : b 3=b 2 := by simp [b,Layout.bd,Spelling.words,List.take,ord]
    exact chain 2 3 4 (by simp [innerCuts,b,ord]) rfl eq rfl rfl (by decide) (by decide) ns.2 none.2
  · obtain ⟨h,ho|hf⟩ := spellings r key
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sp⟩ := ho
      have eq : b 4=b 5 := by simp [b,Layout.bd,Spelling.words,List.take,sp]
      exact chain 2 2 3 (by simp [innerCuts,b,ord]) rfl rfl rfl eq (by decide) (by decide) none.1 ns.2
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,sp,_⟩ := hf
      exact False.elim (ord (by rw [sp]))

end BurnsideOdd.TenRows.SlackRows
