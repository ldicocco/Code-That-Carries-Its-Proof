Part III is about programs that change things. Ownership has already done half of the work:
where the borrow checker can show that nobody else is looking, a proof may treat memory as if
it were a value. This part begins with types that are stricter than Rust's, whose values may
not even be forgotten, and goes on to loops, which need a statement of their own. Then it
leaves the area that the borrow checker protects. Raw pointers and threads need a logic that
can say who owns which piece of memory, and separation logic is that logic.
