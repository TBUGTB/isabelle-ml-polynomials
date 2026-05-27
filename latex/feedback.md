# Kevin

Suggestions and Comments:

- [x] "The most important ML datatypes encountered in Isabelle metaprogramming are typ and term"
      What about thm, cterm, ctyp?
- [x] "the term f x y is encoded as (f $ x) $ y"
      ==> use "f $ x $ y" (optional: add a comment that $ is left associative)
- [x] "This is of course not a convenient way to declare terms..."
      I suggest to put this warning earlier (otherwise "lazy readers" might end up believing this is how to do it)
- [x] "It turns Isabelle values into readable strings, which is convenient when raising errors
      or printing intermediate results" 1. It turns _ML_ values into strings 2. (slightly subjective) It is useful for experimentation, but the final code should use explicit conversion functions
      (i.e. functions mapping to string or Pretty.T) to have full control of the output.
- [x] "but writing ML directly in a theory has the advantage that one can
      experiment interactively". I do not understand this claim: Loading files via ML_file‹...› is just as interactive as using ML‹...›. Maybe the point is that it can be "more convenient" for experimentation to use Isar in the same file as the ML code? (the alternative being a split window: ML file + loading Isar theory)
- [x] "This contains the necessary AFP imports for multivariate polynomials as well as
      auxiliary definitions for this tutorial."
      This note should come much earlier. I got confused that compute_degree does not work only to see the explanation 2 pages later.
- [x] "An important concept in metaprogramming is that of context"
      ==> important concept in _Isabelle/ML_
- [x] "The constant HOL.All has the type (bool ⇒ bool) ⇒ bool"
      Some might wrongly interpret this as this being the constants most general type in HOL.
- [x] compute_degree probably shouldn't work on terms like "@{term "VarP"}" (it is not checked
      if VarP is applied to an argument)!
- [x] Instead of using "Const (@{const*name ...}, ...)", one can use the
      more modern \<^Const>‹...› antiquotations.
      Here are two examples for compute_degree (which also check if the constructors are fully applied using "for *"):
      fun compute*degree (t : term) : int = case t of
      \<^Const>‹ConstP * for _› => 0
      | \<^Const>‹VarP _ for _› => 1
      | \<^Const>‹plus _ for t1 t2› => Int.max (compute*degree t1, compute_degree t2)
      | \<^Const>‹times * for t1 t2› => compute*degree t1 + compute_degree t2
      | x => error ("Cannot calculate degree bound for " ^ @{make_string} x)
      fun compute*degree \<^Const>‹ConstP _ for _› = 0
      | compute*degree \<^Const>‹VarP * for _› = 1
      | compute_degree \<^Const>‹plus _ for t1 t2› = Int.max (compute*degree t1, compute_degree t2)
      | compute_degree \<^Const>‹times * for t1 t2› = compute_degree t1 + compute_degree t2
      | compute_degree x = error ("Cannot calculate degree bound for " ^ @{make_string} x)
- [x] mentioning Christian Urban's Cookbook https://urbanchr.github.io/Cookbook/
      would be appropriate. (its latest update is from 2019, but almost all of it is still correct)
- [x] "If we named our polynomial P, the corresponding definition will be
      stored under the name P*def"
      Unfortunately, this is not necessarily true (the authors are probably aware of this). Consider this:
      definition foo_eq: "foo ≡ undefined"
      thm foo_def (\_undefined*)
      thm foo*eq (\_definitional theorem*)

- [ ] If one tries select and copy the code blocks from the PDF, the line numbers are selected
      as well. Maybe the authors can find a trick such that the code can be copy and pasted directly from the PDF without this annoyance?

- [ ] Instead of "@{const max(nat)} $ compute_degree_term s $ compute_degree_term t",
      one could again
      use the more modern <^Const>‹...› (though in this case, it doesn't really improve readability):
      \<^Const>‹max ‹@{typ nat}› for ‹compute_degree_term s› ‹compute_degree_term t››
- [ ] Same might apply for where we use HOLogic.mk_binrel

# Annie

1. Since we assume a working understanding of Isabelle and ML, maybe we can shorten some of the introduction to hoe to use ML in Isabelle at the beginning of section 2 - the critical information is covered in the rest of the section anyway.
2. I think you already give a high level overview of how the tactic works, but if that can be mapped out a little more explicitly (maybe like a bulleted list of functions and what they do with hyperlinks to the relevant section in the PDF) in the introduction, that could be helpful to people who are interested in a particular part.
3. I think maybe including section 4.1 and 4.2 earlier (maybe at the end of section 2) in the PDF can also give those who have less exposure a deeper introduction to how a ML tactic looks/should be structured as compared to the overview in the introduction. Then, we can sequentially introduce parts of the tactic until lastly we show how to make it usable in Isabelle. I think this would be a little clearer, though the current structure may work better to introduce topics slowly - if the latter is your intention then feel free to ignore what I said :)

# Tobias

- [x] The link in
      Wenzel, M.: The Isabelle/Isar Implementation (2026), https://isabelle.in.tum.de/
      dist/Isabelle2024/doc/implementation.pdf
      does not work. Also: a more recent version would be better.
- [x] Solltet ihr nicht auch euren AFP Eintrag Universal Pairs for
      Diophantine Equations zitieren?
