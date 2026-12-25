def opt_max_or(o1, o2):
    if o1 is None:
        return o2
    if o2 is None:
        return o1
    return o1 if o1 >= o2 else o2
